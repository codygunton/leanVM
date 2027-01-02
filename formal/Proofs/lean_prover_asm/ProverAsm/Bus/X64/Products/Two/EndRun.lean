module

public import ProverAsm.Bus.X64.Products.Round.Frame
public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Kit.Entry
public import ProverAsm.Bus.X64.Products.Two.EndCuts
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Heavy

/-!
# A step of two levels: the first messages go to their words and the weights are freed (5067 to 5159)

`first_end`: from the three messages at 672 and the `SplitEq` at 1216 to the head of the rounds, with the messages where `MessagesAt` has them and without the blocks of the `SplitEq`.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Stages ProverAsm.Statement.Transcript
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open ProverAsm.Bus.X64.Products.Round (limbWord limb_word es_one)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Gkr (Msg)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- Word `i` of the three messages `f`. -/
def msgWord (f : Fin 3 → Msg) (i : Nat) : BitVec 64 := limbWord (f ⟨i / 12 % 3, Nat.mod_lt _ (by decide)⟩ ⟨i / 3 % 4, Nat.mod_lt _ (by decide)⟩) ⟨i % 3, Nat.mod_lt _ (by decide)⟩

theorem msg_in {m0 m : MachineData} {f : Fin 3 → Msg} (h : ∀ t : Fin 3, MsgAt m.dmem (gf m0 (672 + 96 * t.val)) (f t)) {i : Nat} (hi : i < 36) : ByteWord m.dmem (gf m0 (672 + 8 * i)) 8 (msgWord f i) := by
  have h1 := limb_word (es_one (h ⟨i / 12 % 3, Nat.mod_lt _ (by decide)⟩) (i := i / 3 % 4) (by rw [List.length_ofFn]; exact Nat.mod_lt _ (by decide))) ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  rw [List.getElem_ofFn, off, off, ← gf_add, ← gf_add, show 672 + 96 * (i / 12 % 3) + 24 * (i / 3 % 4) + 8 * (i % 3) = 672 + 8 * i by omega] at h1
  exact h1

theorem msg_ghost {m0 : MachineData} {f : Fin 3 → Msg} {a b c d : BitVec 64} {i : Nat} (hi : i < 36) : ghosts m0 (a :: b :: c :: d :: (List.range 36).map (msgWord f)) (22 + i) = msgWord f i := by
  rw [ghosts, ite_eq_right (by omega), show 22 + i - 18 = i + 4 by omega, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_cons_succ, List.getElem?_map]
  rw [List.getElem?_range hi]
  rfl

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {L : List (Nat × Nat)}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps

/-- **The first messages are in the rounds' words, and the weights are freed.** -/
public theorem first_end (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S)
    {W : EqBufs} {eq : ProverAsm.Model.Gkr.SplitEq} {f : Fin 3 → Msg} (P : Path' L hold h0 lines (depth m0) l1 (W.blocks ++ l2) σ' pv sp bytes st.data) (hhold : ∀ b ∈ hold, b ∈ l1 ++ l2) (hL : within EndW.msgL L = true)
    (hw : WeightsAt st.data.dmem (gf m0 1216) W eq) (hm : ∀ t : Fin 3, MsgAt st.data.dmem (gf m0 (672 + 96 * t.val)) (f t)) (hpc : st.pc = Host.addrOf (k + 5067)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = Host.addrOf (k + 5159) → Path' L hold h0 lines (depth m0) l1 l2 σ'' pv sp bytes st'.data → reg st'.data .rbx = 0 →
      (∀ (t : Fin 3) (c : Fin 4) (l : Fin 3), FW m0 st'.data (messageOff.getD (12 * t.val + 3 * c.val + l.val) 0) ((f t c).limb l).lane.toNat) → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have fwOf : ∀ {o i v : Nat}, UsizeAt st.data.dmem (off (gf m0 o) i) v → FW m0 st.data (o + i) v := fun h ↦ by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
    rwa [off, ← gf_add] at this
  have a0 : FW m0 st.data 1216 W.lo.cap := by
    have := hw.lo.1.cap
    exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt this
  have a1 : FW m0 st.data 1224 W.lo.ptr.toNat := fwOf (o := 1216) (i := 8) hw.lo.1.ptr
  have a2 : FW m0 st.data 1240 W.hi.cap := fwOf (o := 1216) (i := 24) hw.hi.1.cap
  have a3 : FW m0 st.data 1248 W.hi.ptr.toNat := by
    have := hw.hi.1.ptr
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    exact fwOf (o := 1216) (i := 24 + 8) this
  have a4 : FW m0 st.data 1264 W.lo8.cap := fwOf (o := 1216) (i := 48) hw.lo8.1.cap
  have a5 : FW m0 st.data 1272 W.lo8.ptr.toNat := by
    have := hw.lo8.1.ptr
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    exact fwOf (o := 1216) (i := 48 + 8) this
  have P0 : Path' EndW.msgL hold st.data lines (depth m0) l1 (W.lo.block 24 ++ (W.hi.block 24 ++ (W.lo8.block 192 ++ l2))) σ' pv sp bytes st.data := by
    have hsub : ∀ b ∈ hold, b ∈ l1 ++ (W.lo.block 24 ++ (W.hi.block 24 ++ (W.lo8.block 192 ++ l2))) := fun b hb ↦
      (List.mem_append.mp (hhold b hb)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))
    have e : W.blocks ++ l2 = W.lo.block 24 ++ (W.hi.block 24 ++ (W.lo8.block 192 ++ l2)) := by simp only [EqBufs.blocks, List.append_assoc]
    exact Path.start (e ▸ P.kept) P.tr hsub
  have sub1 : ∀ b ∈ hold, b ∈ l1 ++ (W.hi.block 24 ++ (W.lo8.block 192 ++ l2)) := fun b hb ↦
    (List.mem_append.mp (hhold b hb)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))
  have sub2 : ∀ b ∈ hold, b ∈ l1 ++ (W.lo8.block 192 ++ l2) := fun b hb ↦ (List.mem_append.mp (hhold b hb)).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)
  refine P0.free_if H (psIn g m0) hfree hSr hp (xs := []) (ws := EndW.msgW) (vs := (List.range 36).map (msgWord f)) (x := 0) (o := 1216) EndW.wLo EndW.lo_ok.1.1 EndW.lo_ok.1.2 a0 a1 hpc (fun _ h ↦ by cases h) (fun w hw' ↦ ?_) (fun _ h ↦ h) sub1 hop hs
    fun st1 st2 σ2 S2 hS hmt hpc2 P2 f2 f12 _ _ hs2 ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw'
    have hi := List.mem_range.mp hi
    refine frame_in H (A := EndW.atLo) rfl (show ByteWord _ _ 8 (ghosts m0 _ (22 + i)) from ?_)
    rw [msg_ghost hi]
    exact msg_in hm hi
  have hcp : EndW.copied S2 = true := by rcases hS with rfl | rfl; exacts [EndW.lo_ok.2.1, EndW.lo_ok.2.2]
  have words : ∀ i < 36, FW m0 st2.data (messageOff.getD i 0) (msgWord f i).toNat := fun i hi ↦ by
    have w := leaf_word hmt (List.all_eq_true.mp hcp i (List.mem_range.mpr hi)) (show (EndW.atLo.regions (ghosts m0 (gotAddr "free" :: 0 :: BitVec.ofNat 64 W.lo.cap :: W.lo.ptr :: (List.range 36).map (msgWord f))))[0]? = some (frameReg m0) from rfl)
    replace w : WordAt st1.data.dmem (frameBase m0 + BitVec.ofNat 64 (messageOff.getD i 0 + 8)) 8 (ghosts m0 (gotAddr "free" :: 0 :: BitVec.ofNat 64 W.lo.cap :: W.lo.ptr :: (List.range 36).map (msgWord f)) (22 + i)).toNat := w
    rw [msg_ghost hi, H.slot] at w
    exact f12.word rfl ((by decide : ∀ i < 36, messageOff.getD i 0 + 8 ≤ 3072) i hi) w
  refine P2.free_if H (psIn g m0) hfree hSr hp (xs := []) (ws := []) (vs := []) (x := 0) (o := 1240) EndW.wHi EndW.hi_ok.1 EndW.hi_ok.2 (f2.word (by decide) (by decide) a2) (f2.word (by decide) (by decide) a3) hpc2
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ h) sub2 hop hs2 fun _ st3 σ3 _ _ _ hpc3 P3 f3 _ _ _ hs3 ↦ ?_
  refine P3.free_if H (psIn g m0) hfree hSr hp (xs := []) (ws := []) (vs := []) (x := 0) (o := 1264) EndW.wLo8 EndW.lo8_ok.1 EndW.lo8_ok.2 (f3.word rfl (by decide) (f2.word (by decide) (by decide) a4))
    (f3.word rfl (by decide) (f2.word (by decide) (by decide) a5)) hpc3 (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ h) hhold hop hs3 fun _ st4 σ4 _ _ _ hpc4 P4 f4 _ _ _ hs4 ↦ ?_
  have hrs : EndW.atZero.regions (ghosts m0 []) = frameReg m0 :: [] := rfl
  refine P4.want H (psIn g m0) hp (c := (0, 0)) EndW.zero_ok.1 EndW.zero_ok.2 hrs (fun _ h ↦ by cases h) .nil hpc4 (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (.inl rfl) (fun w hw p hp' ↦ by rw [List.mem_singleton.mp hw] at hp'; cases hp') hs4 ⟨fun st5 G hs5 hlv ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp']
    exact (P4.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
  obtain ⟨P5, -⟩ := hlv rfl
  obtain ⟨-, f5, -, r5, -, -⟩ := G.live rfl
  refine cont st5 σ4 (G.stop _ rfl) (P.join P5 (fun _ h ↦ h) hL) r5.1 (fun t c l ↦ ?_) hs5
  have hi : 12 * t.val + 3 * c.val + l.val < 36 := by omega
  have ho : ∀ i < 36, messageOff.getD i 0 + 8 ≤ 3072 := by decide
  have := f5.word rfl (ho _ hi) (f4.word rfl (ho _ hi) (f3.word rfl (ho _ hi) (words _ hi)))
  have e1 : (12 * t.val + 3 * c.val + l.val) / 12 % 3 = t.val := by omega
  have e2 : (12 * t.val + 3 * c.val + l.val) / 3 % 4 = c.val := by omega
  have e3 : (12 * t.val + 3 * c.val + l.val) % 3 = l.val := by omega
  simp only [msgWord, e1, e2, e3] at this
  exact this

end

#guard_axioms first_end

end ProverAsm.Bus.X64.Products.Two
