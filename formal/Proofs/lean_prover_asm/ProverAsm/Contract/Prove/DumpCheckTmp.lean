import ProverAsm.Contract.Prove.LayoutFormat
open ProverAsm.Contract.Prove.EntryImage
#eval IO.println s!"DUMPCHECK tables {formatImage.tables.map fun t ↦ (t.1, proveImage.tables.contains t, proveImage.tables.any (·.1 == t.1))}"
#eval IO.println s!"DUMPCHECK parts {formatImage.parts.map fun t ↦ (t.1, proveImage.parts.contains t, proveImage.parts.any (·.1 == t.1))}"
#eval IO.println s!"DUMPCHECK slots {formatImage.slots.map fun t ↦ (t.1, proveImage.slots.contains t, proveImage.slots.any (·.1 == t.1))}"
