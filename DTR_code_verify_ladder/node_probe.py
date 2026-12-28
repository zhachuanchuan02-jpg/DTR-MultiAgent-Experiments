"""Executed by the venv interpreter with -c, without importing the host project."""
import json, pytest, sys

excluded = set(json.loads(sys.argv[1]))
collected = []
reports = {}
assertions = []
class Probe:
    def pytest_make_parametrize_id(self, val):
        import re
        if isinstance(val,str):
            for i,pattern in enumerate((r"\d{2}:\d{2}:\d{2} \d{4}-\d{2}-\d{2}", r"\d{2}-\d{2}-\d{4} \d{2}:\d{2}:\d{2}")):
                if re.fullmatch(pattern,val):return "clock-format-"+str(i)
    @pytest.hookimpl(trylast=True)
    def pytest_collection_modifyitems(self, items):
        collected.extend(item.nodeid for item in items)
        items[:] = [item for item in items if item.nodeid not in excluded]

    def pytest_runtest_makereport(self, item, call):
        if (call.when == 'call' and call.excinfo is not None
                and call.excinfo.errisinstance(AssertionError)):
            assertions.append(item.nodeid)

    def pytest_runtest_logreport(self, report):
        status = 'xfail' if hasattr(report, 'wasxfail') else report.outcome
        reports.setdefault(report.nodeid, []).append([report.when, status])

rc = pytest.main(sys.argv[2:], plugins=[Probe()])
print('\nDTR_NODES=' + json.dumps([collected, reports, assertions]))
sys.exit(rc)
