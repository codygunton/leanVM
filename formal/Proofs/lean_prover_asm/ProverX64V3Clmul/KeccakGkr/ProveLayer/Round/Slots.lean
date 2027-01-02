module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotKit
import ProverAsm.Heavy

/-!
# The slots of the fold's dispatch (x86-64)

`FoldD.slots`: from `7004` over the reading of `TOPOLOGY`, the allocation of a slot of 640 bytes for each thread, and the loops that write `-1` in each slot's first word, to `SlotCut` (`7096`), before the store
to `IN_TASK`; or to a refused allocation.

With `2 ^ 63` bytes of slots or more the code ends at a capacity overflow, so the number of threads is a premise (`threads_room`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverAsm.Contract.Prove.Cut (allocOf)
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- **The first `j` slots are empty**: the slots' block `sl`, `g` segments in RBX. Conditions not shown together. -/
structure SlotI [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb sl : BitVec 64) (g j : Nat) (m : MachineData) : Prop where
  fold : FoldE rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m
  pt : Base (a.call rt S m0) lines ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) sp pf pv σ 16 m
  empty : ∀ w < j, WordAt m.dmem (sl + BitVec.ofNat 64 (640 * w)) 8 18446744073709551615
  rbx : reg m .rbx = BitVec.ofNat 64 g
  rdi : reg m .rdi = lf m0 5312
  r8 : reg m .r8 = sl
  r9 : reg m .r9 = BitVec.ofNat 64 a.X.T
  r10 : reg m .r10 = BitVec.ofNat 64 a.X.T
  r12 : reg m .r12 = BitVec.ofNat 64 (640 * a.X.T)

/-- **Before the store to `IN_TASK`** (`7096`): the job's environment, a slot of 640 bytes for each thread, each one empty; the slots' `Vec` at `49856`, the job's view of it at `11456`, the job's two words at `1120`.
RBX has the number of segments, R15 `IN_TASK`'s address. Conditions not shown together. -/
structure SlotCut [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb sl : BitVec 64) (m : MachineData) : Prop where
  fold : FoldE rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m
  pt : Base (a.call rt S m0) lines ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) sp pf pv σ 16 m
  align : sl.toNat % 128 = 0
  empty : ∀ w < a.X.T, WordAt m.dmem (sl + BitVec.ofNat 64 (640 * w)) 8 18446744073709551615
  vec : FW m0 m 49856 a.X.T ∧ FW m0 m 49864 sl.toNat ∧ FW m0 m 49872 a.X.T
  view : FW m0 m 11456 sl.toNat ∧ FW m0 m 11464 1 ∧ FW m0 m 11472 a.X.T
  job : FW m0 m 1120 (lf m0 11456).toNat ∧ FW m0 m 1128 (lf m0 5312).toNat
  rbx : reg m .rbx = BitVec.ofNat 64 (nextL tw.layout (tw.bound ++ [ch])).segments
  r8 : reg m .r8 = sl
  r9 : reg m .r9 = BitVec.ofNat 64 a.X.T
  r10 : reg m .r10 = BitVec.ofNat 64 a.X.T
  r12 : reg m .r12 = BitVec.ofNat 64 (640 * a.X.T)
  r15 : reg m .r15 = a.X.it

end

public section

theorem slots_site : (7023, some "posix_memalign@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide

section
variable [Host] {k S Sl g j : Nat} {rt : Runtime} {a : LayerArgs} {i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {tw : TailStateW}
  {padsW : Array WRow} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ σ' : RtState} {pw eb sl : BitVec 64} {st s1 : MachineState}

theorem foldK_kept {bl : List Region} (hs : ∀ b ∈ foldBl a i P ch tw pw eb, b ∈ bl) : ∀ b ∈ foldK a i P ch tw pw eb, KeptB (a.call rt S m0) bl b := fun q hq ↦ by
  rcases List.mem_cons.mp hq with rfl | hq
  · exact .inl (hs _ (List.mem_cons_self ..))
  rcases List.mem_cons.mp hq with rfl | hq
  · exact .inl (hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · exact allK_kept (fun b h ↦ hs b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) q hq

namespace SlotI

section
variable (H : SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl g j st.data)
include H

/-- An address in the slots, as a number. -/
theorem tn (he : LEntry (a.call rt S m0)) {u : Nat} (hu : u < 640 * a.X.T) : (sl + BitVec.ofNat 64 u).toNat = sl.toNat + u := by
  have hN : NoWrap sl (640 * a.X.T) := KeptB.ok he H.pt.run (.inl (List.mem_cons_self ..))
  unfold NoWrap at hN
  exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)

/-- **More slots are empty**, by writes in them. -/
theorem grow (he : LEntry (a.call rt S m0)) {n d : Nat} (hle : 640 * j + n ≤ 640 * a.X.T) (p1 : Base (a.call rt S m0) lines ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) sp pf pv σ 16 s1.data)
    (L1 : LSt (a.call rt S m0).dc 16 (KeepBut (a.call rt S m0) σ st.data.dmem (fun _ ↦ False) (BlB [(sl + BitVec.ofNat 64 (640 * j), n)])) [(0, 16)] st.data σ s1.data)
    (hr : ∀ r ∈ lpR, reg s1.data r = reg st.data r) (hw : ∀ t < d, WordAt s1.data.dmem (sl + BitVec.ofNat 64 (640 * (j + t))) 8 18446744073709551615) :
    SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl g (j + d) s1.data := by
  have hsub : ∀ q, InRange (sl + BitVec.ofNat 64 (640 * j)) n q → InRange sl (640 * a.X.T) q := fun q hq ↦ sub_in (b := (sl, 640 * a.X.T)) hle hq
  have hnd := run_nodup H.pt.run
  have hne : ∀ b ∈ foldK a i P ch tw pw eb, b ≠ (sl, 640 * a.X.T) := fun b hb e ↦ by
    subst e
    have hpos := (H.pt.run.blocks _ (List.mem_cons_self ..)).2.1
    have h0 : InRange sl (640 * a.X.T) sl := by unfold InRange; rw [BitVec.sub_self]; exact hpos
    rcases foldK_kept (rt := rt) (S := S) (m0 := m0) (bl := foldBl a i P ch tw pw eb) (fun _ h ↦ h) _ hb with h1 | h1
    · exact (List.nodup_cons.mp hnd).1 h1
    · exact (H.pt.run.block_off he (List.mem_cons_self ..) h0).2.2 ⟨_, h1, h0⟩
  have E1 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16)] st.data.dmem s1.data.dmem :=
    walk_eff he H.pt.run L1 (foldK_kept fun _ h ↦ List.mem_cons_of_mem _ h) fun b hb ↦ ⟨(sl, 640 * a.X.T), .inl (List.mem_cons_self ..), fun h ↦ hne _ h rfl, by rw [List.mem_singleton.mp hb]; exact hsub⟩
  refine ⟨H.fold.eff E1 (by decide) (p1.sub (List.sublist_cons_self ..)), p1, fun w hw' ↦ ?_, (hr _ (by simp)).trans H.rbx, (hr _ (by simp)).trans H.rdi, (hr _ (by simp)).trans H.r8, (hr _ (by simp)).trans H.r9,
    (hr _ (by simp)).trans H.r10, (hr _ (by simp)).trans H.r12⟩
  by_cases hwj : w < j
  · refine (H.empty w hwj).of_agree fun t ht ↦ ?_
    have hin : InRange sl (640 * a.X.T) (sl + BitVec.ofNat 64 (640 * w) + BitVec.ofNat 64 t) := by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
    refine (L1.keep _ ⟨KeptB.keep he H.pt.run (.inl (List.mem_cons_self ..)) hin, id, ?_⟩).1
    rintro ⟨b, hb, hq⟩
    rw [List.mem_singleton] at hb; subst hb
    obtain ⟨u, hu, e⟩ := eq_add_of_inRange hq
    simp only [Prove.add_add_ofNat] at e
    have e' := congrArg BitVec.toNat e
    rw [H.tn he (by omega), H.tn he (by simp only at hu; omega)] at e'
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hwj)
    exact hw t (by omega)

/-- **A turn's region** of the walk: `n` bytes from slot `j`. -/
theorem reg1 (he : LEntry (a.call rt S m0)) {n : Nat} (hn : 0 < n) (hle : 640 * j + n ≤ 640 * a.X.T) :
    ∀ b ∈ [(sl + BitVec.ofNat 64 (640 * j), n)], Reg1 (a.call rt S m0).dc st.data b ∧ ∀ q, InRange b.1 b.2 q → Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) q := fun b hb ↦ by
  rw [List.mem_singleton.mp hb]
  exact ⟨KeptB.sub (b := (sl, 640 * a.X.T)) he H.pt.run H.pt.rsp H.pt.df (.inl (List.mem_cons_self ..)) hn hle, fun q hq ↦ .inr ⟨_, (List.mem_cons_self ..), sub_in (b := (sl, 640 * a.X.T)) hle hq⟩⟩

end

/-- At the end of the slots, or at the last ones, fewer than four. -/
@[expose] def AfterFour (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb sl : BitVec 64) (g : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 7083) ∧ SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl g a.X.T st.data) ∨
    st.pc = Host.addrOf (k + 7070) ∧ 0 < a.X.T % 4 ∧ SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl g (4 * (a.X.T / 4)) st.data ∧ reg st.data .rcx = BitVec.ofNat 64 (4 * (a.X.T / 4)) ∧
      reg st.data .rax = BitVec.ofNat 64 (a.X.T % 4)

/-- **The loop that empties four slots a turn** (`7059`). -/
theorem four (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63) (f : Nat) : ∀ {t : Nat} {st : MachineState}, a.X.T / 4 = t + f + 1 → st.pc = Host.addrOf (k + 7059) →
    SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl g (4 * t) st.data → reg st.data .rcx = BitVec.ofNat 64 (4 * t) → reg st.data .rsi = sl + BitVec.ofNat 64 (640 * (4 * t)) →
    reg st.data .rdx = BitVec.ofNat 64 (4 * (a.X.T / 4)) → reg st.data .rax = BitVec.ofNat 64 (a.X.T % 4) → Eventually (step1 Host.exe) (AfterFour k rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl g) st := by
  induction f with
  | zero | succ f ih =>
    intro t st ht hpc H cx si dx ax
    have hle : 640 * (4 * t) + 2560 ≤ 640 * a.X.T := by omega
    refine H.pt.walkS hp he hpc 0 (fx := []) (w := [(sl + BitVec.ofNat 64 (640 * (4 * t)), 2560)]) (r := []) seRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (H.reg1 he (by decide) hle) (fun _ h ↦ absurd h List.not_mem_nil)
      (List.pairwise_singleton _ _) (fun _ _ _ h ↦ absurd h List.not_mem_nil) ⟨?_, trivial⟩ trivial trivial trivial trivial fun T hTm s1 W p1 L1 ↦ ?_
    · show reg st.data .rsi = Env.base _ 1 + BitVec.ofInt 64 0
      rw [si, Env.base_eq (b := sl + BitVec.ofNat 64 (640 * (4 * t))) (n := 2560) rfl]
      exact (BitVec.add_zero _).symm
    have hb1 : (sE st.data (a.call rt S m0) [] [(sl + BitVec.ofNat 64 (640 * (4 * t)), 2560)] [] (Host.addrOf (k + 0)).toBitVec).base 1 = sl + BitVec.ofNat 64 (640 * (4 * t)) := Env.base_eq (n := 2560) rfl
    have main : ∀ u cs, T = toSE u cs → SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl g (4 * (t + 1)) s1.data ∧ reg s1.data .rcx = BitVec.ofNat 64 (4 * (t + 1)) ∧
        reg s1.data .rsi = sl + BitVec.ofNat 64 (640 * (4 * (t + 1))) ∧ reg s1.data .rdx = BitVec.ofNat 64 (4 * (a.X.T / 4)) ∧ reg s1.data .rax = BitVec.ofNat 64 (a.X.T % 4) := by
      rintro u cs rfl
      have kr : ∀ r ∈ [Reg64.rax, .rdx] ++ lpR, reg s1.data r = reg st.data r := fun r hr ↦ W.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      refine ⟨H.grow he hle p1 L1 (fun r hr ↦ kr r (List.mem_append_right _ hr)) fun u hu ↦ ?_, ?_, ?_, (kr .rdx (by simp)).trans dx, (kr .rax (by simp)).trans ax⟩
      · have := W.words (1, 640 * u, emW) (by interval_cases u <;> simp [toSE])
        rw [hb1, Prove.add_add_ofNat] at this
        rw [show 640 * (4 * t + u) = 640 * (4 * t) + 640 * u by omega]
        exact this
      · refine (W.regs (.rcx, .bin .add .W64 (.lit 4) (.reg .rcx)) (by simp [toSE])).trans ?_
        show BitVec.ofNat 64 4 + reg st.data .rcx = _
        rw [cx, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
      · refine (W.regs (.rsi, .ptr 1 2560) (by simp [toSE])).trans ?_
        show Env.base _ 1 + BitVec.ofInt 64 2560 = _
        rw [hb1, show BitVec.ofInt 64 2560 = BitVec.ofNat 64 2560 by decide, Prove.add_add_ofNat]; exact congrArg (sl + BitVec.ofNat 64 ·) (by omega)
    have c4 : e4C.eval (sE st.data (a.call rt S m0) [] [(sl + BitVec.ofNat 64 (640 * (4 * t)), 2560)] [] (Host.addrOf (k + 0)).toBitVec) = !decide (a.X.T / 4 = t + 1) := by
      show (!decide (reg st.data .rdx = BitVec.ofNat 64 4 + reg st.data .rcx)) = _
      rw [dx, cx, ← BitVec.ofNat_add, decNat (by omega) (by omega)]
      exact congrArg _ (decide_eq_decide.mpr (by omega))
    have c5 : r4C.eval (sE st.data (a.call rt S m0) [] [(sl + BitVec.ofNat 64 (640 * (4 * t)), 2560)] [] (Host.addrOf (k + 0)).toBitVec) = decide (a.X.T % 4 = 0) := by
      show decide (reg st.data .rax &&& reg st.data .rax = BitVec.ofNat 64 0) = _
      rw [BitVec.and_self, ax, decNat (by omega) (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm
    rcases hTm with rfl | rfl | rfl
    · have q4 := c4.symm.trans (W.conds (e4C, true) (by simp [toSE]))
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at q4
      obtain ⟨m1, m2, m3, m4, m5⟩ := main _ _ rfl
      first
        | exact absurd ht q4
        | exact ih (by omega) W.stop m1 m2 m3 m4 m5
    · have q4 := c4.symm.trans (W.conds (e4C, false) (by simp [toSE]))
      have q5 := c5.symm.trans (W.conds (r4C, true) (by simp [toSE]))
      simp only [Bool.not_eq_false', decide_eq_true_eq] at q4 q5
      obtain ⟨m1, -⟩ := main _ _ rfl
      rw [show 4 * (t + 1) = a.X.T by omega] at m1
      exact .done _ (.inl ⟨W.stop, m1⟩)
    · have q4 := c4.symm.trans (W.conds (e4C, false) (by simp [toSE]))
      have q5 := c5.symm.trans (W.conds (r4C, false) (by simp [toSE]))
      simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at q4 q5
      obtain ⟨m1, m2, -, -, m5⟩ := main _ _ rfl
      rw [← q4] at m1 m2
      exact .done _ (.inr ⟨W.stop, by omega, m1, m2, m5⟩)

/-- **The loop over the last slots** (`7078`), `t` of them empty. -/
theorem last (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (f : Nat) : ∀ {t : Nat} {st : MachineState}, a.X.T % 4 = t + f + 1 → st.pc = Host.addrOf (k + 7078) →
    SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl g (4 * (a.X.T / 4) + t) st.data → reg st.data .rcx = sl + BitVec.ofNat 64 (640 * (4 * (a.X.T / 4))) → reg st.data .rdx = BitVec.ofNat 64 (640 * t) →
    reg st.data .rax = BitVec.ofNat 64 (640 * (a.X.T % 4)) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7083) ∧ SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl g a.X.T st'.data) st := by
  induction f with
  | zero | succ f ih =>
    intro t st ht hpc H cx dx ax
    have hle : 640 * (4 * (a.X.T / 4) + t) + 8 ≤ 640 * a.X.T := by omega
    refine H.pt.walkS hp he hpc 0 (fx := []) (w := [(sl + BitVec.ofNat 64 (640 * (4 * (a.X.T / 4) + t)), 8)]) (r := []) sgRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (H.reg1 he (by decide) hle) (fun _ h ↦ absurd h List.not_mem_nil)
      (List.pairwise_singleton _ _) (fun _ _ _ h ↦ absurd h List.not_mem_nil) trivial ⟨?_, trivial⟩ trivial trivial trivial fun T hTm s1 W p1 L1 ↦ ?_
    · show reg st.data .rcx + reg st.data .rdx = Env.base _ 1 + BitVec.ofInt 64 0
      rw [cx, dx, Env.base_eq (b := sl + BitVec.ofNat 64 (640 * (4 * (a.X.T / 4) + t))) (n := 8) rfl, Prove.add_add_ofNat, ← Nat.mul_add]
      exact (BitVec.add_zero _).symm
    have hb1 : (sE st.data (a.call rt S m0) [] [(sl + BitVec.ofNat 64 (640 * (4 * (a.X.T / 4) + t)), 8)] [] (Host.addrOf (k + 0)).toBitVec).base 1 = sl + BitVec.ofNat 64 (640 * (4 * (a.X.T / 4) + t)) := Env.base_eq (n := 8) rfl
    have main : ∀ u b, T = toSG u b → SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl g (4 * (a.X.T / 4) + (t + 1)) s1.data ∧ reg s1.data .rcx = sl + BitVec.ofNat 64 (640 * (4 * (a.X.T / 4))) ∧
        reg s1.data .rdx = BitVec.ofNat 64 (640 * (t + 1)) ∧ reg s1.data .rax = BitVec.ofNat 64 (640 * (a.X.T % 4)) := by
      rintro u b rfl
      have kr : ∀ r ∈ [Reg64.rax, .rcx] ++ lpR, reg s1.data r = reg st.data r := fun r hr ↦ W.keptS (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      refine ⟨H.grow he (d := 1) hle p1 L1 (fun r hr ↦ kr r (List.mem_append_right _ hr)) fun u hu ↦ ?_, (kr .rcx (by simp)).trans cx, ?_, (kr .rax (by simp)).trans ax⟩
      · obtain rfl : u = 0 := by omega
        have := W.words (1, 0, emW) (by simp [toSG])
        rw [hb1, Prove.add_add_ofNat] at this
        exact this
      · refine (W.regs (.rdx, .bin .add .W64 (.lit 640) (.reg .rdx)) (by simp [toSG])).trans ?_
        show BitVec.ofNat 64 640 + reg st.data .rdx = _
        rw [dx, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
    have c1 : e1C.eval (sE st.data (a.call rt S m0) [] [(sl + BitVec.ofNat 64 (640 * (4 * (a.X.T / 4) + t)), 8)] [] (Host.addrOf (k + 0)).toBitVec) = !decide (a.X.T % 4 = t + 1) := by
      show (!decide (reg st.data .rax = BitVec.ofNat 64 640 + reg st.data .rdx)) = _
      rw [dx, ax, ← BitVec.ofNat_add, decNat (by omega) (by omega)]
      exact congrArg _ (decide_eq_decide.mpr (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm
    rcases hTm with rfl | rfl
    · have q1 := c1.symm.trans (W.conds (e1C, true) (by simp [toSG]))
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at q1
      obtain ⟨m1, m2, m3, m4⟩ := main _ _ rfl
      first
        | exact absurd ht q1
        | exact ih (by omega) W.stop m1 m2 m3 m4
    · have q1 := c1.symm.trans (W.conds (e1C, false) (by simp [toSG]))
      simp only [Bool.not_eq_false', decide_eq_true_eq] at q1
      obtain ⟨m1, -⟩ := main _ _ rfl
      rw [show 4 * (a.X.T / 4) + (t + 1) = a.X.T by omega] at m1
      exact .done _ ⟨W.stop, m1⟩

/-- **The words of the slots** (`7083` to `7096`): the slots' `Vec`, the job's view, and the test of `IN_TASK`, which is not set. -/
theorem words (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hT : 640 * a.X.T < 2 ^ 63) (hg : g = (nextL tw.layout (tw.bound ++ [ch])).segments) (hal : sl.toNat % 128 = 0)
    (H : SlotI rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl g a.X.T st.data) (hpc : st.pc = Host.addrOf (k + 7083)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 7096) ∧ SlotCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl st'.data) st := by
  have hit := H.fold.keep.held.words1.inTask
  refine H.pt.walkS hp he hpc 0 (fx := []) (w := []) (r := [(a.X.it, 1)]) shRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun b hb ↦ List.mem_singleton.mp hb ▸ H.pt.run.itReg he H.pt.rsp H.pt.df) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial ⟨?_, trivial⟩ trivial trivial trivial fun T hTm s1 W p1 L1 ↦ ?_
  · refine (fl_eval64 (c := a.call rt S m0) hit).trans ?_
    rw [Env.base_eq (b := a.X.it) (n := 1) rfl]
    exact (BitVec.add_zero _).symm
  set env := sE st.data (a.call rt S m0) [] [] [(a.X.it, 1)] (Host.addrOf (k + 0)).toBitVec with hEnv
  simp only [toSH, List.mem_cons, List.not_mem_nil, or_false] at hTm
  rcases hTm with rfl | rfl
  · have h0 : (Sym.load 1 0 1).eval env = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (r := 1) (off := 0) (by
      rw [Env.base_eq (b := a.X.it) (n := 1) rfl, show a.X.it + BitVec.ofNat 64 0 = a.X.it from BitVec.add_zero _]; exact H.pt.run.disp.pub.inTask)
    have hc : (!CmpOp.apply .eq .W8 ((Sym.load 1 0 1).eval env) (BitVec.ofNat 64 0)) = true := W.conds (.not (.cmp .eq .W8 (.load 1 0 1) (.lit 0)), true) (by simp)
    rw [h0] at hc
    exact absurd hc (by decide)
  have E1 : Eff (a.call rt S m0) (foldK a i P ch tw pw eb) [(0, 16), (1136, 1152), (11472, 11496), (49872, 49896)] st.data.dmem s1.data.dmem :=
    walk_eff he H.pt.run L1 (foldK_kept fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ absurd h List.not_mem_nil
  have E2 : Eff (a.call rt S m0) [(sl, 640 * a.X.T)] [(0, 16), (1136, 1152), (11472, 11496), (49872, 49896)] st.data.dmem s1.data.dmem :=
    walk_eff he H.pt.run L1 (fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact .inl (List.mem_cons_self ..)) fun _ h ↦ absurd h List.not_mem_nil
  have kr : ∀ r ∈ [Reg64.rbx, .r8, .r9, .r10, .r12], reg s1.data r = reg st.data r := fun r hr ↦ W.keptS (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  have wp : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ ([(0, 49872, .reg .r9), (0, 49880, .reg .r8), (0, 49888, .reg .r10), (0, 11472, .reg .r8), (0, 11480, .lit 1), (0, 11488, .reg .r10), (0, 1136, .ptr 0 11472),
      (0, 1144, .reg .rdi)] : List (Nat × Nat × Sym)) → v.eval env = y → FW m0 s1.data o y.toNat := fun {o v y} hv he' ↦ fw_of (c := a.call rt S m0) (W.wordS (r := 0) hv rfl he')
  have w : ∀ {o : Nat} {v : Sym} {y : Nat}, (0, o + 16, v) ∈ ([(0, 49872, .reg .r9), (0, 49880, .reg .r8), (0, 49888, .reg .r10), (0, 11472, .reg .r8), (0, 11480, .lit 1), (0, 11488, .reg .r10), (0, 1136, .ptr 0 11472),
      (0, 1144, .reg .rdi)] : List (Nat × Nat × Sym)) → v.eval env = BitVec.ofNat 64 y → y < 2 ^ 64 → FW m0 s1.data o y := fun {o v y} hv he' hy ↦ by
    have := wp hv he'
    rwa [nat64 hy] at this
  have t64 : a.X.T < 2 ^ 64 := by omega
  exact .done _ ⟨W.stop, {
    fold := H.fold.eff E1 (by decide) (p1.sub (List.sublist_cons_self ..)), pt := p1, align := hal
    empty := fun u hu ↦ wordSame (E2.blk (b := (sl, 640 * a.X.T)) (List.mem_singleton_self _)) (H.empty u hu) fun t ht ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
    vec := ⟨w (v := .reg .r9) (by simp) H.r9 t64, wp (v := .reg .r8) (by simp) H.r8, w (v := .reg .r10) (by simp) H.r10 t64⟩
    view := ⟨wp (v := .reg .r8) (by simp) H.r8, w (v := .lit 1) (by simp) rfl (by decide), w (v := .reg .r10) (by simp) H.r10 t64⟩
    job := ⟨wp (by simp) ((ev_ptr0 (c := a.call rt S m0) 11472).trans (lf_eq (a.call rt S m0) 11456).symm), wp (v := .reg .rdi) (by simp) H.rdi⟩
    rbx := hg ▸ (kr _ (by simp)).trans H.rbx, r8 := (kr _ (by simp)).trans H.r8, r9 := (kr _ (by simp)).trans H.r9, r10 := (kr _ (by simp)).trans H.r10, r12 := (kr _ (by simp)).trans H.r12
    r15 := (W.regs (.r15, fL 24) (by simp)).trans (fl_eval64 (c := a.call rt S m0) hit) }⟩

end SlotI

end

end

#guard_axioms SlotI.four
#guard_axioms SlotI.last
#guard_axioms SlotI.words

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
