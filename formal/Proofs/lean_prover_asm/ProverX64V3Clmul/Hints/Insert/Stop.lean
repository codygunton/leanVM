module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Insert.Exec
public import ProverX64V3Clmul.Hints.RunKit

/-!
# `Index::insert`'s paths to a stop (x86-64)

`Index::insert` can stop at `capacity_overflow` (`18`, from `2 ^ 58` slots on) and at a failed
allocation's `handle_error` (`177`, `181`): from there the call's walk (`s18`, ...) reaches the
entry, in the environment of the return slot below RSP alone. Its two bounds checks (`170`, `173`)
never fail (`Place.lean`).
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Execute.IndexInsert
open ProverAsm.Runtime

public section

variable [Host] {C : RunCfg} {k : Nat}

/-- **A call of a stop entry `l`**: from directive `i`, whose walk is one call of `l`, the machine reaches it with the literal
RDI that the walk gives, the 8 bytes below RSP data memory. -/
theorem to_stop (hC : C.OkW) (hp : Placed code k) {i j : Nat} {l : Label} {cs : List (SBool × Bool)}
    {S' : SState} (hw : run code (jumpTable code) [] i stopS = some [⟨cs, S', .call l j⟩])
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) (hnw : NoWrap (rspOf st.data - 8#64) 8)
    (hst : ∀ i < 8, C.Mine (rspOf st.data - 8#64 + BitVec.ofNat 64 i)) :
    Eventually C.tr (fun st ↦ st.pc = Kraken.label! l ∧ ∀ v, S'.reg .rdi = some (.lit v) → reg st.data .rdi = BitVec.ofNat 64 v) st := by
  let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Env.WF.toWFRo (Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (.cons (fun _ h ↦ by cases h) .nil))
  have hm : Match env stopS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = rspOf st.data - 8#64 + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.sub_add_cancel]
  have hR : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n, C.Mine (b + BitVec.ofNat 64 i) := by
    intro r b n hb i hi
    match r, hb with
    | 0, hb =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hst i hi
    | _ + 1, hb => cases hb
  exact walkE hC.toOk hp hw hwf ⟨rfl, trivial⟩ (fun r b n hb i hi ↦ (hR r b n hb i hi _).1)
    (fun r b n hb _ i hi ↦ (hR r b n hb i hi _).2) hpc hm ⟨fun st' ⟨hm', _, hok⟩ ↦ .done _ ⟨hok.1, fun _ h ↦ hm'.regs .rdi _ h⟩, trivial⟩

/-- **A leaf at a stop cut**: from a cut whose region 0 is the frame (ghost 17, 88 bytes), a leaf
with RSP at the frame's `8` reaches the entry its call (`hw`) names. -/
theorem stop_leaf (hC : C.OkW) (hp : Placed code k) {m0 : MachineData} {rel : Option (BitVec 64 → Prop)} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 80 Out H c P g st rel)
    (h0 : c.rs[0]? = some (17, 88)) (hst : ∀ i < 8, C.Mine (g 17 + BitVec.ofNat 64 i)) {S : SState} (hm : Match (c.envAt k g st.data) S st'.data)
    (hsp : S.reg .rsp = some (.ptr 0 8)) {i j : Nat} {l : Label} {cs : List (SBool × Bool)}
    {S' : SState} (hw : run code (jumpTable code) [] i stopS = some [⟨cs, S', .call l j⟩])
    (hpc : st'.pc = Host.addrOf (k + i)) :
    Eventually C.tr (fun st ↦ st.pc = Kraken.label! l ∧ ∀ v, S'.reg .rdi = some (.lit v) → reg st.data .rdi = BitVec.ofNat 64 v) st' := by
  have hb : (c.envAt k g st.data).regions[0]? = some (g 17, 88) := by
    show (c.regions g)[0]? = _
    rw [Cut.regions_get, h0]; rfl
  have hr : rspOf st'.data = g 17 + 8#64 := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hsp]; exact eval_ptr hb 8
  have hr8 : rspOf st'.data - 8#64 = g 17 := by rw [hr, BitVec.add_sub_cancel]
  have hnw := hA.wf.noWrap 0 _ _ hb
  refine to_stop hC hp hw hpc (fun j hj ↦ ?_) ?_ (by rw [hr8]; exact hst)
  · rw [hr8]
    exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ hb j (by omega))
  · rw [hr8]; unfold NoWrap; omega

end

end ProverX64V3Clmul.Hints.Insert
