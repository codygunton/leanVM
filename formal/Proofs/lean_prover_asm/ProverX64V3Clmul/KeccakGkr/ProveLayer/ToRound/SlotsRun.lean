module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PtRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotKit
import ProverAsm.Heavy

/-!
# The first table's slots in `prove_layer` (x86-64)

- `SlJ`: the first `j` slots are empty; `SlJ.four`, `SlJ.last`: the loops that write them;
- `SlJ.rest`: the last slots, from `5163`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.Cut (allocOf)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open Round

@[expose] public section

/-- **The first `j` slots are empty**, from the memory `d0`: the slots' block `sl`, and the blocks `K` that stay. -/
structure SlJ [Host] (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (sl : BitVec 64) (K : List Region) (d0 : DataMem) (r13 : BitVec 64) (j : Nat) (m : MachineData) : Prop where
  pt : Base c lines ((sl, 640 * c.X.T) :: bl) sp pf pv σ 16 m
  eff : Eff c K [(0, 16)] d0 m.dmem
  empty : ∀ w < j, WordAt m.dmem (sl + BitVec.ofNat 64 (640 * w)) 8 18446744073709551615
  rdi : reg m .rdi = sl
  r8 : reg m .r8 = BitVec.ofNat 64 (640 * c.X.T)
  r9 : reg m .r9 = BitVec.ofNat 64 c.X.T
  r12 : reg m .r12 = BitVec.ofNat 64 c.X.T
  r13 : reg m .r13 = r13

end

public section

variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl K : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {sl r13 : BitVec 64} {d0 : DataMem} {j Si : Nat} {st s1 s0 : MachineState} {M : MachineState → Prop}

namespace SlJ

section
variable (H : SlJ c lines bl sp pf pv σ sl K d0 r13 j st.data)
include H

theorem tn (he : LEntry c) {u : Nat} (hu : u < 640 * c.X.T) : (sl + BitVec.ofNat 64 u).toNat = sl.toNat + u := by
  have hN : NoWrap sl (640 * c.X.T) := KeptB.ok he H.pt.run (.inl (List.mem_cons_self ..))
  unfold NoWrap at hN
  exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)

/-- **More slots are empty**, by writes in them. -/
theorem grow (he : LEntry c) (hK : ∀ b ∈ K, KeptB c bl b) {n d : Nat} (hle : 640 * j + n ≤ 640 * c.X.T) (p1 : Base c lines ((sl, 640 * c.X.T) :: bl) sp pf pv σ 16 s1.data)
    (L1 : LSt c.dc 16 (KeepBut c σ st.data.dmem (fun _ ↦ False) (BlB [(sl + BitVec.ofNat 64 (640 * j), n)])) [(0, 16)] st.data σ s1.data)
    (hr : ∀ r ∈ lqR, reg s1.data r = reg st.data r) (hw : ∀ t < d, WordAt s1.data.dmem (sl + BitVec.ofNat 64 (640 * (j + t))) 8 18446744073709551615) : SlJ c lines bl sp pf pv σ sl K d0 r13 (j + d) s1.data := by
  have hsub : ∀ q, InRange (sl + BitVec.ofNat 64 (640 * j)) n q → InRange sl (640 * c.X.T) q := fun q hq ↦ sub_in (b := (sl, 640 * c.X.T)) hle hq
  have hnd := run_nodup H.pt.run
  have hne : ∀ b ∈ K, b ≠ (sl, 640 * c.X.T) := fun b hb e ↦ by
    subst e
    have hpos := (H.pt.run.blocks _ (List.mem_cons_self ..)).2.1
    have h0 : InRange sl (640 * c.X.T) sl := by unfold InRange; rw [BitVec.sub_self]; exact hpos
    rcases hK _ hb with h1 | h1
    · exact (List.nodup_cons.mp hnd).1 h1
    · exact (H.pt.run.block_off he (List.mem_cons_self ..) h0).2.2 ⟨_, h1, h0⟩
  have E1 : Eff c K [(0, 16)] st.data.dmem s1.data.dmem :=
    walk_eff he H.pt.run L1 (fun b hb ↦ (hK b hb).imp_left (List.mem_cons_of_mem _)) fun b hb ↦ ⟨(sl, 640 * c.X.T), .inl (List.mem_cons_self ..), fun h ↦ hne _ h rfl, by rw [List.mem_singleton.mp hb]; exact hsub⟩
  refine ⟨p1, H.eff.trans E1, fun w hw' ↦ ?_, (hr _ (by simp)).trans H.rdi, (hr _ (by simp)).trans H.r8, (hr _ (by simp)).trans H.r9, (hr _ (by simp)).trans H.r12, (hr _ (by simp)).trans H.r13⟩
  by_cases hwj : w < j
  · refine (H.empty w hwj).of_agree fun t ht ↦ ?_
    have hin : InRange sl (640 * c.X.T) (sl + BitVec.ofNat 64 (640 * w) + BitVec.ofNat 64 t) := by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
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
theorem reg1 (he : LEntry c) {n : Nat} (hn : 0 < n) (hle : 640 * j + n ≤ 640 * c.X.T) :
    ∀ b ∈ [(sl + BitVec.ofNat 64 (640 * j), n)], Reg1 c.dc st.data b ∧ ∀ q, InRange b.1 b.2 q → Ours c ((sl, 640 * c.X.T) :: bl) q := fun b hb ↦ by
  rw [List.mem_singleton.mp hb]
  exact ⟨KeptB.sub (b := (sl, 640 * c.X.T)) he H.pt.run H.pt.rsp H.pt.df (.inl (List.mem_cons_self ..)) hn hle, fun q hq ↦ .inr ⟨_, (List.mem_cons_self ..), sub_in (b := (sl, 640 * c.X.T)) hle hq⟩⟩

end

/-- At the end of the slots, or at the last ones, fewer than four. -/
@[expose] def After (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (sl : BitVec 64) (K : List Region) (d0 : DataMem) (r13 : BitVec 64) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 5176) ∧ SlJ c lines bl sp pf pv σ sl K d0 r13 c.X.T st.data) ∨
    st.pc = Host.addrOf (k + 5163) ∧ 0 < c.X.T % 4 ∧ SlJ c lines bl sp pf pv σ sl K d0 r13 (4 * (c.X.T / 4)) st.data ∧ reg st.data .rcx = BitVec.ofNat 64 (4 * (c.X.T / 4)) ∧ reg st.data .rax = BitVec.ofNat 64 (c.X.T % 4)

/-- **The loop that empties four slots a turn** (`5152`). -/
theorem four (hp : NativeRustcX64.Placed code k) (he : LEntry c) (hK : ∀ b ∈ K, KeptB c bl b) (hT : 640 * c.X.T < 2 ^ 63) (f : Nat) : ∀ {t : Nat} {st : MachineState}, c.X.T / 4 = t + f + 1 → st.pc = Host.addrOf (k + 5152) →
    SlJ c lines bl sp pf pv σ sl K d0 r13 (4 * t) st.data → reg st.data .rcx = BitVec.ofNat 64 (4 * t) → reg st.data .rsi = sl + BitVec.ofNat 64 (640 * (4 * t)) →
    reg st.data .rdx = BitVec.ofNat 64 (4 * (c.X.T / 4)) → reg st.data .rax = BitVec.ofNat 64 (c.X.T % 4) → Eventually (step1 Host.exe) (After k c lines bl sp pf pv σ sl K d0 r13) st := by
  induction f with
  | zero | succ f ih =>
    intro t st ht hpc H cx si dx ax
    have hle : 640 * (4 * t) + 2560 ≤ 640 * c.X.T := by omega
    refine H.pt.walkS hp he hpc 0 (fx := []) (w := [(sl + BitVec.ofNat 64 (640 * (4 * t)), 2560)]) (r := []) qeRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (H.reg1 he (by decide) hle) (fun _ h ↦ absurd h List.not_mem_nil)
      (List.pairwise_singleton _ _) (fun _ _ _ h ↦ absurd h List.not_mem_nil) ⟨?_, trivial⟩ trivial trivial trivial trivial fun T hTm s1 W p1 L1 ↦ ?_
    · show reg st.data .rsi = Env.base _ 1 + BitVec.ofInt 64 0
      rw [si, Env.base_eq (b := sl + BitVec.ofNat 64 (640 * (4 * t))) (n := 2560) rfl]
      exact (BitVec.add_zero _).symm
    have hb1 : (sE st.data c [] [(sl + BitVec.ofNat 64 (640 * (4 * t)), 2560)] [] (Host.addrOf (k + 0)).toBitVec).base 1 = sl + BitVec.ofNat 64 (640 * (4 * t)) := Env.base_eq (n := 2560) rfl
    have main : ∀ u cs, T = toLE u cs → SlJ c lines bl sp pf pv σ sl K d0 r13 (4 * (t + 1)) s1.data ∧ reg s1.data .rcx = BitVec.ofNat 64 (4 * (t + 1)) ∧
        reg s1.data .rsi = sl + BitVec.ofNat 64 (640 * (4 * (t + 1))) ∧ reg s1.data .rdx = BitVec.ofNat 64 (4 * (c.X.T / 4)) ∧ reg s1.data .rax = BitVec.ofNat 64 (c.X.T % 4) := by
      rintro u cs rfl
      have kr : ∀ r ∈ [Reg64.rax, .rdx] ++ lqR, reg s1.data r = reg st.data r := fun r hr ↦ W.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      refine ⟨H.grow he hK hle p1 L1 (fun r hr ↦ kr r (List.mem_append_right _ hr)) fun u hu ↦ ?_, ?_, ?_, (kr .rdx (by simp)).trans dx, (kr .rax (by simp)).trans ax⟩
      · have := W.words (1, 640 * u, emW) (by interval_cases u <;> simp [toLE])
        rw [hb1, Prove.add_add_ofNat] at this
        rw [show 640 * (4 * t + u) = 640 * (4 * t) + 640 * u by omega]
        exact this
      · refine (W.regs (.rcx, .bin .add .W64 (.lit 4) (.reg .rcx)) (by simp [toLE])).trans ?_
        show BitVec.ofNat 64 4 + reg st.data .rcx = _
        rw [cx, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
      · refine (W.regs (.rsi, .ptr 1 2560) (by simp [toLE])).trans ?_
        show Env.base _ 1 + BitVec.ofInt 64 2560 = _
        rw [hb1, show BitVec.ofInt 64 2560 = BitVec.ofNat 64 2560 by decide, Prove.add_add_ofNat]; exact congrArg (sl + BitVec.ofNat 64 ·) (by omega)
    have c4 : e4C.eval (sE st.data c [] [(sl + BitVec.ofNat 64 (640 * (4 * t)), 2560)] [] (Host.addrOf (k + 0)).toBitVec) = !decide (c.X.T / 4 = t + 1) := by
      show (!decide (reg st.data .rdx = BitVec.ofNat 64 4 + reg st.data .rcx)) = _
      rw [dx, cx, ← BitVec.ofNat_add, decNat (by omega) (by omega)]
      exact congrArg _ (decide_eq_decide.mpr (by omega))
    have c5 : r4C.eval (sE st.data c [] [(sl + BitVec.ofNat 64 (640 * (4 * t)), 2560)] [] (Host.addrOf (k + 0)).toBitVec) = decide (c.X.T % 4 = 0) := by
      show decide (reg st.data .rax &&& reg st.data .rax = BitVec.ofNat 64 0) = _
      rw [BitVec.and_self, ax, decNat (by omega) (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm
    rcases hTm with rfl | rfl | rfl
    · have q4 := c4.symm.trans (W.conds (e4C, true) (by simp [toLE]))
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at q4
      obtain ⟨m1, m2, m3, m4, m5⟩ := main _ _ rfl
      first
        | exact absurd ht q4
        | exact ih (by omega) W.stop m1 m2 m3 m4 m5
    · have q4 := c4.symm.trans (W.conds (e4C, false) (by simp [toLE]))
      have q5 := c5.symm.trans (W.conds (r4C, true) (by simp [toLE]))
      simp only [Bool.not_eq_false', decide_eq_true_eq] at q4 q5
      obtain ⟨m1, -⟩ := main _ _ rfl
      rw [show 4 * (t + 1) = c.X.T by omega] at m1
      exact .done _ (.inl ⟨W.stop, m1⟩)
    · have q4 := c4.symm.trans (W.conds (e4C, false) (by simp [toLE]))
      have q5 := c5.symm.trans (W.conds (r4C, false) (by simp [toLE]))
      simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at q4 q5
      obtain ⟨m1, m2, -, -, m5⟩ := main _ _ rfl
      rw [← q4] at m1 m2
      exact .done _ (.inr ⟨W.stop, by omega, m1, m2, m5⟩)

/-- **The loop over the last slots** (`5171`), `t` of them empty. -/
theorem last (hp : NativeRustcX64.Placed code k) (he : LEntry c) (hK : ∀ b ∈ K, KeptB c bl b) (f : Nat) : ∀ {t : Nat} {st : MachineState}, c.X.T % 4 = t + f + 1 → st.pc = Host.addrOf (k + 5171) →
    SlJ c lines bl sp pf pv σ sl K d0 r13 (4 * (c.X.T / 4) + t) st.data → reg st.data .rcx = sl + BitVec.ofNat 64 (640 * (4 * (c.X.T / 4))) → reg st.data .rdx = BitVec.ofNat 64 (640 * t) → reg st.data .rax = BitVec.ofNat 64 (640 * (c.X.T % 4)) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5176) ∧ SlJ c lines bl sp pf pv σ sl K d0 r13 c.X.T st'.data) st := by
  induction f with
  | zero | succ f ih =>
    intro t st ht hpc H cx dx ax
    have hle : 640 * (4 * (c.X.T / 4) + t) + 8 ≤ 640 * c.X.T := by omega
    refine H.pt.walkS hp he hpc 0 (fx := []) (w := [(sl + BitVec.ofNat 64 (640 * (4 * (c.X.T / 4) + t)), 8)]) (r := []) qgRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (H.reg1 he (by decide) hle) (fun _ h ↦ absurd h List.not_mem_nil)
      (List.pairwise_singleton _ _) (fun _ _ _ h ↦ absurd h List.not_mem_nil) trivial ⟨?_, trivial⟩ trivial trivial trivial fun T hTm s1 W p1 L1 ↦ ?_
    · show reg st.data .rcx + reg st.data .rdx = Env.base _ 1 + BitVec.ofInt 64 0
      rw [cx, dx, Env.base_eq (b := sl + BitVec.ofNat 64 (640 * (4 * (c.X.T / 4) + t))) (n := 8) rfl, Prove.add_add_ofNat, ← Nat.mul_add]
      exact (BitVec.add_zero _).symm
    have hb1 : (sE st.data c [] [(sl + BitVec.ofNat 64 (640 * (4 * (c.X.T / 4) + t)), 8)] [] (Host.addrOf (k + 0)).toBitVec).base 1 = sl + BitVec.ofNat 64 (640 * (4 * (c.X.T / 4) + t)) := Env.base_eq (n := 8) rfl
    have main : ∀ u b, T = toLG u b → SlJ c lines bl sp pf pv σ sl K d0 r13 (4 * (c.X.T / 4) + (t + 1)) s1.data ∧ reg s1.data .rcx = sl + BitVec.ofNat 64 (640 * (4 * (c.X.T / 4))) ∧
        reg s1.data .rdx = BitVec.ofNat 64 (640 * (t + 1)) ∧ reg s1.data .rax = BitVec.ofNat 64 (640 * (c.X.T % 4)) := by
      rintro u b rfl
      have kr : ∀ r ∈ [Reg64.rax, .rcx] ++ lqR, reg s1.data r = reg st.data r := fun r hr ↦ W.keptS (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      refine ⟨H.grow he hK (d := 1) hle p1 L1 (fun r hr ↦ kr r (List.mem_append_right _ hr)) fun u hu ↦ ?_, (kr .rcx (by simp)).trans cx, ?_, (kr .rax (by simp)).trans ax⟩
      · obtain rfl : u = 0 := by omega
        have := W.words (1, 0, emW) (by simp [toLG])
        rw [hb1, Prove.add_add_ofNat] at this
        exact this
      · refine (W.regs (.rdx, .bin .add .W64 (.lit 640) (.reg .rdx)) (by simp [toLG])).trans ?_
        show BitVec.ofNat 64 640 + reg st.data .rdx = _
        rw [dx, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
    have c1 : Round.e1C.eval (sE st.data c [] [(sl + BitVec.ofNat 64 (640 * (4 * (c.X.T / 4) + t)), 8)] [] (Host.addrOf (k + 0)).toBitVec) = !decide (c.X.T % 4 = t + 1) := by
      show (!decide (reg st.data .rax = BitVec.ofNat 64 640 + reg st.data .rdx)) = _
      rw [dx, ax, ← BitVec.ofNat_add, decNat (by omega) (by omega)]
      exact congrArg _ (decide_eq_decide.mpr (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hTm
    rcases hTm with rfl | rfl
    · have q1 := c1.symm.trans (W.conds (Round.e1C, true) (by simp [toLG]))
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at q1
      obtain ⟨m1, m2, m3, m4⟩ := main _ _ rfl
      first
        | exact absurd ht q1
        | exact ih (by omega) W.stop m1 m2 m3 m4
    · have q1 := c1.symm.trans (W.conds (Round.e1C, false) (by simp [toLG]))
      simp only [Bool.not_eq_false', decide_eq_true_eq] at q1
      obtain ⟨m1, -⟩ := main _ _ rfl
      rw [show 4 * (c.X.T / 4) + (t + 1) = c.X.T by omega] at m1
      exact .done _ ⟨W.stop, m1⟩

/-- **The last slots** (`5163` to `5176`). -/
theorem rest (hp : NativeRustcX64.Placed code k) (he : LEntry c) (hK : ∀ b ∈ K, KeptB c bl b) (h0 : 0 < c.X.T % 4) (A : st.pc = Host.addrOf (k + 5163)) (H : SlJ c lines bl sp pf pv σ sl K d0 r13 (4 * (c.X.T / 4)) st.data)
    (cx : reg st.data .rcx = BitVec.ofNat 64 (4 * (c.X.T / 4))) (ax : reg st.data .rax = BitVec.ofNat 64 (c.X.T % 4)) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5176) ∧ SlJ c lines bl sp pf pv σ sl K d0 r13 c.X.T st'.data) st := by
  refine H.pt.walkS hp he A 0 (fx := []) (w := []) (r := []) qfRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hTm s1 W p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hTm
  have kr : ∀ r ∈ lqR, reg s1.data r = reg st.data r := fun r hr ↦ W.keptS (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
  have E1 : Eff c ((sl, 640 * c.X.T) :: K) [(0, 16)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 (fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ .inl (List.mem_cons_self ..)) fun hb ↦ (hK b hb).imp_left (List.mem_cons_of_mem _)) fun _ h ↦ absurd h List.not_mem_nil
  have J : SlJ c lines bl sp pf pv σ sl K d0 r13 (4 * (c.X.T / 4) + 0) s1.data := ⟨p1, H.eff.trans (E1.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)), fun w hw ↦ wordSame (E1.blk (b := (sl, 640 * c.X.T)) (List.mem_cons_self ..)) (H.empty w hw) fun i hi ↦ by
      rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (show 640 * w + i < 640 * c.X.T by omega),
    (kr _ (by simp)).trans H.rdi, (kr _ (by simp)).trans H.r8, (kr _ (by simp)).trans H.r9, (kr _ (by simp)).trans H.r12, (kr _ (by simp)).trans H.r13⟩
  refine last hp he hK (c.X.T % 4 - 1) (t := 0) (by omega) W.stop J ?_ (W.regs (.rdx, .lit 0) (by simp [toLF])) ?_
  · refine (W.regs (.rcx, .bin .add .W64 (.reg .rdi) (.bin .shl .W64 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 4))) (.lit 7))) (by simp [toLF])).trans ?_
    show reg st.data .rdi + BinOp.apply .shl .W64 (reg st.data .rcx + reg st.data .rcx * BitVec.ofNat 64 4) (BitVec.ofNat 64 7) = _
    rw [H.rdi, cx, slot640]
  · refine (W.regs (.rax, .bin .add .W64 r7 (.bin .mul .W64 r7 (.lit 4))) (by simp [toLF])).trans ?_
    show BinOp.apply .shl .W32 (reg st.data .rax) (BitVec.ofNat 64 7) + BinOp.apply .shl .W32 (reg st.data .rax) (BitVec.ofNat 64 7) * BitVec.ofNat 64 4 = _
    rw [ax, Round.shl32_7 (Nat.mod_lt _ (by decide))]

end SlJ

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.SlJ.four
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.SlJ.rest
