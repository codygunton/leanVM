import Bridge.SphincsAsm.Statement.BinaryX64
import Bridge.XmssAsm.Statement.BinaryX64
import Bridge.VmAsm.Statement.BinaryX64

/-! Each present specification of main that a trusted statement names has the flag off. -/

open NativeRustcX64.BinaryBridge

example (mode) : (SphincsAsm.Statement.BinaryX64.sphincsX64ElfSpecFor mode).shareRodata = false := rfl
example (mode) : (XmssAsm.Statement.BinaryX64.xmssX64ElfSpecFor mode).shareRodata = false := rfl
example : VmAsm.Statement.BinaryX64.vmX64ElfSpec.shareRodata = false := rfl
