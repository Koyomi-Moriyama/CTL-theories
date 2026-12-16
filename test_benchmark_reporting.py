#!/usr/bin/env python3
"""Regression tests for aggregate-only reference results and duplicates."""
import tempfile
from pathlib import Path
import csv
import unittest
from run_benchmarks import report


class AggregateResults(unittest.TestCase):
    def classify(self, outcomes, expected_sat, expected_unsat, unknown=0, duplicate=False):
        total=len(outcomes)
        group=dict(group='g',archive='test',family='mixed',complexity=1,variant='original',
            expected_total=total,expected_sat=expected_sat,expected_unsat=expected_unsat,
            expected_unknown=unknown,reference_source='data_file')
        records=[dict(archive='test',member=f'formula-{i}',line=1,family='mixed',complexity=1,
            variant='original',sequence=i+1,group='g',uid='same' if duplicate else str(i),
            characters=1,expected='UNKNOWN') for i in range(total)]
        results={r['uid']:dict(uid=r['uid'],outcome=outcome,wall_seconds=0.01,
            cpu_seconds=0.01,returncode=0,stderr='') for r,outcome in zip(records,outcomes)}
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)
            summary=report(path,records,{'g':group},results)
            with (path/'groups.csv').open() as f:
                actual=next(csv.DictReader(f))
        return actual,summary

    def test_mixed_group_matches_totals(self):
        actual,_=self.classify(['SAT','UNSAT'],1,1)
        self.assertEqual(actual['comparison'],'MATCH')

    def test_mixed_group_mismatch(self):
        actual,_=self.classify(['SAT','SAT'],1,1)
        self.assertEqual(actual['comparison'],'MISMATCH')

    def test_timeout_is_not_unsat_or_success(self):
        actual,_=self.classify(['SAT','TIMEOUT'],1,1)
        self.assertEqual(actual['comparison'],'INCOMPLETE')
        self.assertEqual(actual['actual_unsat'],'0')

    def test_partial_run_can_already_exceed_reference(self):
        actual,_=self.classify(['SAT','SAT','TIMEOUT'],1,2)
        self.assertEqual(actual['comparison'],'MISMATCH')

    def test_unknown_reference_is_not_claimed_verified(self):
        actual,_=self.classify(['SAT'],0,0,1)
        self.assertEqual(actual['comparison'],'REFERENCE_INCOMPLETE')

    def test_duplicate_preserves_instance_counts(self):
        actual,summary=self.classify(['SAT','SAT'],2,0,duplicate=True)
        self.assertEqual(actual['comparison'],'MATCH')
        self.assertEqual(actual['actual_sat'],'2')
        self.assertEqual(summary['unique_executed'],1)


if __name__=='__main__':
    unittest.main()
