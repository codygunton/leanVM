module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Call
public import ProverAsm.Commit.X64.Finish.Kit

/-!
# A drop's return

`Done`: the return to the caller with `DropOut` on every block the value owns. `ret_done`: a `ret`
leaf with every block freed. `tail_free`: a tail call of `free` on the last live block (`jmpq
*free@GOTPCREL(%rip)` with the frame popped), whose return is the drop's.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Commit.X64.Finish (tailOk At2.tail)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F : Nat} {σ0 : RtState} {rs xs : List (BitVec 64 × Nat)}
  {m0 : MachineData}

/-- **Where a drop's run ends**: its return, with `DropOut` on the blocks `xs`. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (xs : List (BitVec 64 × Nat)) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DropOut rt S σ0 xs m0 st.data

/-- **The memory of a leaf that leaves the function**, every write on the frame or the outer memory:
the runtime's `RtPost` from the entry with the blocks freed so far. -/
theorem rtPost_leave (h : DropIn rt S σ0 rs xs m0) (hS : F ≤ S) {Fr L : List (BitVec 64 × Nat)}
    {σ : RtState} {d : MachineData} (hp : (L ++ Fr).Perm xs)
    (hrt : RtF rt σ0 m0 Fr σ d) (hsv : Saved m0 d)
    (hso : SameOutside m0.dmem d.dmem (fun a => scratch m0 S a ∨ Out F xs σ0 S m0 a ∨ Unm m0 a)) :
    RtPost rt S σ0 σ (InRegions xs) m0 d := by
  have hC := ctx h hS
  refine ⟨hsv, hrt.1.1, hrt.1.2.1, hso.mono fun a h' => ?_, fun a ho => ?_, hrt.1.2.2⟩
  · rcases h' with h' | h' | h'
    · exact .inr (.inl h')
    · rcases out_scratch hC h' with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · rcases rtF_own hp hrt ho with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')

/-- **The return**, every block freed. -/
theorem ret_done (h : DropIn rt S σ0 rs xs m0) (hS : F ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std F c = true)
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (c.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk F c.toCut Sy a lim = true) (hl : LimF F (c.dirty ++ lim) = true)
    (hM : Mem rt σ0 m0 xs [] st.data) : Done rt S σ0 xs m0 st' := by
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  have hw : writesWithin Sy lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hl2 : LimF F lim = true := by
    simp only [LimF, List.all_append, Bool.and_eq_true] at hl ⊢; exact hl.2
  obtain ⟨Fr, hdf, hp, ⟨σ, σr, hrt, h0, h1⟩, -, hhole⟩ := mem_leaf h hS hA hc hm hw hl2 hM
  refine ⟨e1, e2, σ, rtPost_leave h hS hp hrt e3 (e4.mono fun p h' => ?_),
    h0.trans (List.Perm.append_left _ (by simpa using h1.symm)), hdf, hhole⟩
  rcases h' with h' | h' | h' | h'
  · exact .inl (lim_frame h hS hA hc hl h').2.2.2.2
  · exact h'.elim (fun h' => .inr (.inl (.inl h'))) fun h' => .inr (.inr h')
  · exact .inr (.inl h')
  · exact .inr (.inr h')

/-- **The tail call of `free` on the last live block `x`**, RDI its address. -/
theorem tail_free (h : DropIn rt S σ0 rs xs m0) (hS : F ≤ S) (hfree : FreeSpec rt Sr) (hSr : Sr ≤ S)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std F c = true)
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Kraken.label! "free")
    {lim : List (Nat × Nat × Nat)} (hok : tailOk F c.toCut Sy lim = true) (hl : LimF F (c.dirty ++ lim) = true)
    {x : BitVec 64 × Nat} (hM : Mem rt σ0 m0 xs [x] st.data) (hrdi : reg st'.data .rdi = x.1) :
    Eventually (step1 Host.exe) (Done rt S σ0 xs m0) st' := by
  have hC := ctx h hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨e1, e2, e3, e4⟩ := At2.tail hA hm hok
  have hw : writesWithin Sy lim = true := by
    simp only [tailOk, Bool.and_eq_true] at hok; exact hok.1.2
  have hl2 : LimF F lim = true := by
    simp only [LimF, List.all_append, Bool.and_eq_true] at hl ⊢; exact hl.2
  have hM' := mem_leaf h hS hA hc hm hw hl2 hM
  obtain ⟨Fr, hdf, hp, ⟨σ, σr, hrt, h0, h1⟩, hkeep, hhole⟩ := id hM'
  have hso : SameOutside m0.dmem st'.data.dmem (fun a => scratch m0 S a ∨ Out F xs σ0 S m0 a ∨ Unm m0 a) :=
    e4.mono fun p h' => by
      rcases h' with h' | h' | h' | h'
      · exact .inl (lim_frame h hS hA hc hl h').2.2.2.2
      · exact h'.elim (fun h' => .inr (.inl (.inl h'))) fun h' => .inr (.inr h')
      · exact .inr (.inl h')
      · exact .inr (.inr h')
  have hpost0 := rtPost_leave h hS hp hrt e3 hso
  have hin : DropIn rt Sr σ [] [x] st'.data :=
    callee_in h (F := 0) (by omega) (L' := []) (by simp) (by rw [e1]; exact (BitVec.sub_zero _).symm) e3.2
      hdf hp hrt h1 (by simp) (by simp)
  obtain ⟨hPc, hQ⟩ := free_call hin hrdi
  obtain ⟨d, pc⟩ := st'
  simp only at hpc
  subst hpc
  refine Eventually.mono (hfree σ x.2 d hPc) fun st'' ⟨hpc', hrsp', hq⟩ => ?_
  obtain ⟨σ', hrp, hl', hdf', hhole'⟩ := hQ _ hq
  have hx : x ∈ xs := hp.mem_iff.mp (List.mem_append_left _ List.mem_cons_self)
  refine ⟨hpc'.trans e2, by rw [hrsp']; simp only at e1 ⊢; rw [e1], σ',
    ProverAsm.Commit.X64.Finish.RtPost.trans hpost0 hrp e1 hSr (fun a ⟨y, hy, hin'⟩ => ⟨y, by
      simp only [List.mem_singleton] at hy; subst hy; exact hx, hin'⟩) hS0, ?_, hdf', hhole.trans hhole'⟩
  refine h0.trans (List.Perm.append_left _ ?_)
  exact (List.perm_append_left_iff [x]).mp (h1.symm.trans hl')

end

end

end ProverAsm.Bus.X64.LayoutOf.Drops
