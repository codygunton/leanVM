module

public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverAsm.Contract.Prove.ReturnsWarm
public import ProverAsm.Contract.Prove.ColdStatics
import ProverAsm.Heavy

/-!
# The larger image has what the smaller one has

`proveImageAll` lists the statics of the ready state and of the frame of a call, and all that the setups read, as
`proveImage` does.
-/

namespace ProverAsm.Contract.Prove.EntryImage

public section

theorem proveImageAll_statics : HasStatics proveImageAll := proveImage_statics.mono prove_sub_all

theorem proveImageAll_return : HasReturn proveImageAll :=
  ⟨fun l hl ↦ prove_sub_all.statics (proveImage_return.statics l hl),
    fun l hl ↦ prove_sub_all.locals (proveImage_return.locals l hl)⟩

theorem setup_sub_proveAll : setupImage.Sub proveImageAll := setup_sub_prove.trans prove_sub_all

end

#guard_axioms proveImageAll_statics
#guard_axioms proveImageAll_return
#guard_axioms setup_sub_proveAll

end ProverAsm.Contract.Prove.EntryImage
