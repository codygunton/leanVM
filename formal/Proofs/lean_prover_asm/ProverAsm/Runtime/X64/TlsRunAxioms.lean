module

import ProverAsm.Runtime.X64.TlsReal
import ProverAsm.Runtime.X64.TlsStubWeak

/-! The axioms of the prototype. -/

/-- info: 'ProverAsm.Runtime.TlsRun.run_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProverAsm.Runtime.TlsRun.run_sites

/-- info: 'ProverAsm.Runtime.TlsRun.stub_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProverAsm.Runtime.TlsRun.stub_reach

/-- info: 'ProverAsm.Runtime.TlsRun.stub_can' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProverAsm.Runtime.TlsRun.stub_can

/-- info: 'ProverAsm.Runtime.TlsRun.stub_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProverAsm.Runtime.TlsRun.stub_weak

/-- info: 'ProverAsm.Runtime.TlsRun.pair_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProverAsm.Runtime.TlsRun.pair_run

/-- info: 'ProverAsm.Runtime.TlsRun.outside_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProverAsm.Runtime.TlsRun.outside_end

/-- info: 'ProverAsm.Runtime.TlsRun.entry_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProverAsm.Runtime.TlsRun.entry_ne

/-- info: 'ProverAsm.Runtime.TlsRun.worker_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProverAsm.Runtime.TlsRun.worker_run

/-- info: 'ProverAsm.Runtime.TlsRun.dispatcher_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProverAsm.Runtime.TlsRun.dispatcher_site

/-- info: 'ProverAsm.Runtime.TlsRun.worker_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProverAsm.Runtime.TlsRun.worker_site

/-- info: 'ProverAsm.Runtime.TlsRun.RtCallInOpen.strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProverAsm.Runtime.TlsRun.RtCallInOpen.strong
