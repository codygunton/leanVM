module

public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Task
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure0
public meta import ProverX64V3Clmul.KeccakGkr.OpenFolds.Walks
import ProverAsm.Heavy

/-!
# `step_sums`' folds: a claim's walk

- `Lay.blks`: the blocks of the `BitFold`s of `n` groups from `s`, the newest first; `FoldsAt`: these groups' places in the output hold their
  `BitFold`s with these blocks.
- `entry_go`, `epilogue`: the prologue and the return. `tasks_go`: the loop on the tasks.
- `claim_go`: the claim's walk, `Lay.segsN` segment ends, to its return with `FoldsAt` for its groups.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure0
open ProverX64V3Clmul.BitFold (inRange_of_lt tableBytes entryBytes)
open ProverX64V3Clmul.KeccakGkr.Prove (FoldAt AgreeOn)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (WinOk Wins RegOk wenv ldW ld at0 ptr0 add_off apart_of_off ofNat_inj)

@[expose] public section

/-- The blocks of the `BitFold`s of the groups `s` to `s + n - 1`, whose places `tn` says, the newest first. -/
def Lay.blks (y : Lay) (tn : Nat → BitVec 64 × BitVec 64) (s : Nat) : Nat → List (BitVec 64 × Nat)
  | 0 => []
  | n + 1 => y.nB (s + n) (tn (s + n)).2 :: y.tB (s + n) (tn (s + n)).1 :: y.blks tn s n

/-- The segment ends of `n` tasks from `t`. -/
def Lay.segsN (y : Lay) : Nat → Nat → Nat
  | _, 0 => 0
  | t, n + 1 => y.segsN (t + 1) n + y.segs t

/-- **The groups `s` to `s + n - 1` have their `BitFold`s in the output**, with the blocks `bs`. -/
def FoldsAt (y : Lay) (s n : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∃ tn, bs = y.blks tn s n ∧ (∀ u < n, FoldAt d (y.outA (s + u)) (y.row (s + u)) (tn (s + u)).1 (tn (s + u)).2) ∧ ∀ b ∈ bs, b.1 ≠ 0 ∧ NoWrap b.1 b.2

/-- **Between two tasks**: the first `n` groups of the claim are done, and their blocks are data memory off the claim's other bytes. -/
structure Mids [Kraken.Labels] (x : Ctx) (n : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  folds : FoldsAt x.y x.start n bs d
  map : ∀ b ∈ bs, Mapped d b.1 b.2
  off : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ AllocRd x.S x.R x.W x.m0 [] q
  out : ∀ t, x.start ≤ t → t < x.stop → Mapped d (x.y.outA t) 56

/-- **The claim's return.** -/
structure Done [Kraken.Labels] (x : Ctx) (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  pc : st.pc = retOf x.m0
  rsp : rspOf st.data = rspOf x.m0 + 8#64
  regs : ∀ g, calleeSaved g = true → st.data.regs.get64 g = x.m0.regs.get64 g
  df : st.data.df = false
  folds : FoldsAt x.y x.start (x.stop - x.start) bs st.data.dmem

end

sym_walk w0 := run code jt [17, 176] 0 s0
sym_walk w176 := run code jt [] 176 frS

public section

/-! ## The blocks -/

theorem blks_congr (y : Lay) {tn tn' : Nat → BitVec 64 × BitVec 64} {s : Nat} : ∀ {n : Nat}, (∀ u < n, tn (s + u) = tn' (s + u)) → y.blks tn s n = y.blks tn' s n
  | 0, _ => rfl
  | n + 1, h => by rw [Lay.blks, Lay.blks, h n (Nat.lt_succ_self n), blks_congr y fun u hu ↦ h u (Nat.lt_succ_of_lt hu)]

theorem blks_mem (y : Lay) (tn : Nat → BitVec 64 × BitVec 64) (s : Nat) : ∀ {n u : Nat}, u < n →
    y.tB (s + u) (tn (s + u)).1 ∈ y.blks tn s n ∧ y.nB (s + u) (tn (s + u)).2 ∈ y.blks tn s n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, u, h => by
    by_cases e : u = n
    · subst e; exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := blks_mem y tn s (n := n) (u := u) (by omega)
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)⟩

/-- **The done groups in a memory that agrees** on their places in the output and on their blocks. -/
theorem FoldsAt.agree {y : Lay} {s n : Nat} {bs : List (BitVec 64 × Nat)} {d d' : DataMem} (h : FoldsAt y s n bs d)
    (ho : ∀ u < n, ∀ i < 56, d'.get? (y.outA (s + u) + BitVec.ofNat 64 i) = d.get? (y.outA (s + u) + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ bs, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) : FoldsAt y s n bs d' := by
  obtain ⟨tn, rfl, h1, h2⟩ := h
  exact ⟨tn, rfl, fun u hu ↦ foldAt_move (h1 u hu) (ho u hu) (hb _ (blks_mem y tn s hu).1) (hb _ (blks_mem y tn s hu).2), h2⟩

section
variable [Kraken.Labels] {x : Ctx} {n : Nat} {bs : List (BitVec 64 × Nat)}

omit [Kraken.Labels] in
/-- Two groups' places in the output are apart. -/
theorem outA_apart {y : Lay} (h : NoWrap y.buf (56 * y.gs.length)) {t t' : Nat} (ht : t < y.gs.length) (ht' : t' < y.gs.length) {q : BitVec 64}
    (hq : InRange (y.outA t) 56 q) (hq' : InRange (y.outA t') 56 q) : t = t' := by
  unfold NoWrap at h
  have e : ∀ t, t < y.gs.length → (y.outA t).toNat = y.buf.toNat + 56 * t := fun t ht ↦ Sym.toNat_add_ofNat _ _ (by omega)
  have h1 := (Sym.inRange_iff (by rw [e t ht]; omega)).1 hq
  have h2 := (Sym.inRange_iff (by rw [e t' ht']; omega)).1 hq'
  rw [e t ht] at h1
  rw [e t' ht'] at h2
  omega

end

section
variable [Host] {k kn : Nat} {x : Ctx} {n : Nat} {bs : List (BitVec 64 × Nat)} {End : List (BitVec 64 × Nat) → MachineState → Prop}

/-- **One more group is done.** -/
theorem Mids.step (hx : x.Ok) {d0 : DataMem} (h : Mids x n bs d0) (hn : x.start + n < x.stop) {T N : BitVec 64} {s : MachineState}
    (hD : AtDone x k bs d0 (x.start + n) T N s) : Mids x (n + 1) (x.y.nB (x.start + n) N :: x.y.tB (x.start + n) T :: bs) s.data.dmem := by
  have hle := hx.le
  obtain ⟨⟨tn, hbs, h1, h2⟩, h3, h4, h5⟩ := h
  have out' : ∀ {q : BitVec 64} {t : Nat}, x.start ≤ t → t < x.stop → InRange (x.y.outA t) 56 q → x.W q := fun {q t} h1 h2 hq ↦ by
    have hw : NoWrap (x.y.outA t) 56 := by
      have := hx.outNw
      unfold NoWrap at this ⊢
      unfold Lay.outA
      rw [Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hw).1 hq).1 ((Sym.inRange_iff hw).1 hq).2
    exact (hx.out t h1 h2).2 u hu
  have sb : ∀ b ∈ bs, ∀ i < b.2, s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = d0.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ by
    have hq := inRange_of_lt b.1 hi
    exact hD.kp _ (.inr (.inr (.inr (.inr ⟨b, hb, hq⟩)))) (fun hs ↦ h4 b hb _ hq (.inr (.inr (.inl hs)))) (h3 b hb i hi)
      fun ho ↦ h4 b hb _ hq (.inr (.inl (out' (by omega) hn ho)))
  have so : ∀ t, x.start ≤ t → t < x.stop → t ≠ x.start + n → ∀ i < 56, s.data.dmem.get? (x.y.outA t + BitVec.ofNat 64 i) = d0.get? (x.y.outA t + BitVec.ofNat 64 i) :=
    fun t ht ht' hne i hi ↦ by
      have hw := (hx.out t ht ht').2 i hi
      exact hD.kp _ (.inr (.inl hw)) (hx.wstk _ hw) (h5 t ht ht' i hi) fun ho ↦ hne (outA_apart hx.outNw (by omega) (by omega) (inRange_of_lt _ hi) ho)
  let tn' : Nat → BitVec 64 × BitVec 64 := fun t ↦ if t = x.start + n then (T, N) else tn t
  have e1 : tn' (x.start + n) = (T, N) := by simp [tn']
  have e2 : ∀ u < n, tn' (x.start + u) = tn (x.start + u) := fun u hu ↦ by simp only [tn']; rw [ite_eq_right (by omega)]
  have hbs' : x.y.nB (x.start + n) N :: x.y.tB (x.start + n) T :: bs = x.y.blks tn' x.start (n + 1) := by
    rw [Lay.blks, e1, blks_congr x.y e2, hbs]
  refine ⟨⟨tn', hbs', fun u hu ↦ ?_, ?_⟩, ?_, ?_, fun t ht ht' ↦ ?_⟩
  · by_cases e : u = n
    · subst e; rw [e1]; exact hD.fold
    · have hu' : u < n := by omega
      rw [e2 u hu']
      have hm := blks_mem x.y tn x.start hu'
      rw [← hbs] at hm
      exact foldAt_move (h1 u hu') (so _ (by omega) (by omega) (by omega)) (sb _ hm.1) (sb _ hm.2)
  · intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨hD.blockN.ne, hD.blockN.noWrap⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨hD.blockT.ne, hD.blockT.noWrap⟩
      · exact h2 b hb
  · intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hD.blockN.mapped
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact hD.blockT.mapped
      · exact fun i hi ↦ by rw [sb b hb i hi]; exact h3 b hb i hi
  · intro b hb q hq hr
    have hr' : AllocRd x.S x.R x.W x.m0 [] q := hr
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hD.blockN.off q hq (hr'.more fun _ h ↦ absurd h List.not_mem_nil)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact hD.blockT.off q hq (hr'.more fun _ h ↦ absurd h List.not_mem_nil)
      · exact h4 b hb q hq hr
  · by_cases e : t = x.start + n
    · subst e; exact hD.outM
    · exact fun i hi ↦ by rw [so t ht ht' e i hi]; exact h5 t ht ht' i hi

/-- **The loop on the tasks.** -/
theorem tasks_go (hx : x.Ok) (hp : Placed code k) (hpn : Placed Field.BitFoldNew.code kn) (hst : ∀ s, ClaimNull (foldCalls k kn) s → x.stp s)
    (fin : ∀ bs s, At x k 176 [] s → FoldsAt x.y x.start (x.stop - x.start) bs s.data.dmem → x.Go End 0 bs s) : ∀ (r n : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState),
      x.start + n + (r + 1) = x.stop → AtHead x k (x.start + n) st → Mids x n bs st.data.dmem → x.Go End (x.y.segsN (x.start + n) (r + 1)) bs st := by
  intro r
  induction r with
  | zero =>
    intro n bs st hr h hM
    refine task_go hx hp hpn hst (Nat.le_add_right _ _) (by omega) h (hM.out _ (by omega) (by omega))
      (fun b hb q hq hf ↦ hM.off b hb q hq hf.rd) fun T N s hD ↦ ?_
    rcases hD.next with ⟨-, h1⟩ | ⟨h1, -⟩
    · refine fin _ s h1 ?_
      have := (hM.step hx (by omega) hD).folds
      rwa [show n + 1 = x.stop - x.start by omega] at this
    · omega
  | succ r ih =>
    intro n bs st hr h hM
    refine task_go hx hp hpn hst (Nat.le_add_right _ _) (by omega) h (hM.out _ (by omega) (by omega))
      (fun b hb q hq hf ↦ hM.off b hb q hq hf.rd) fun T N s hD ↦ ?_
    rcases hD.next with ⟨h1, -⟩ | ⟨-, h1, h2, h3, h4⟩
    · omega
    · exact ih (n + 1) _ s (by omega) ⟨h1, h2, h3, h4⟩ (hM.step hx (by omega) hD)

/-! ## The entry and the return -/

/-- **The return.** -/
theorem epilogue (hx : x.Ok) (hp : Placed code k) {st : MachineState} (h : At x k 176 [] st) (hf : FoldsAt x.y x.start (x.stop - x.start) bs st.data.dmem) :
    Eventually (x.w.tr bs) (Done x bs) st := by
  have W := winsFr (bs := bs) hx h.mem
  refine W.walk hp w176 (ret := 0) h.pc (frMatch h.rsp) ⟨trivial, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ⟨?_, ?_, fun g hg ↦ ?_, h1.df.trans h.df, ?_⟩, trivial⟩
  · refine h3.trans ?_
    have eB : x.B + BitVec.ofNat 64 208 = rspOf x.m0 := BitVec.sub_add_cancel _ _
    have hm0 : Mapped x.m0.dmem (rspOf x.m0) 8 := fun i hi ↦ by
      obtain ⟨h1, h2, h3⟩ := hx.stack
      have := h3 (x.S + i) (by omega)
      rwa [← add_off, BitVec.sub_add_cancel] at this
    have hw : WordAt x.m0.dmem (rspOf x.m0) 8 (word x.m0.dmem (rspOf x.m0)).toNat := LibcWitness.wordAt_of_byteOf fun i hi ↦ by
      rw [List.getElem_map, List.getElem_range]; exact Sym.get?_of_word hm0 (by simpa using hi)
    show Int64.ofBitVec ((wenv st.data [(x.B, 216)] [] 0).load 0 208 8) = _
    rw [ldW (env := wenv st.data [(x.B, 216)] [] 0) (b := x.B) (v := word x.m0.dmem (rspOf x.m0)) rfl (by
      show WordAt st.data.dmem _ 8 _
      rw [eB]
      exact hw.of_agree fun i hi ↦ by rw [← eB, add_off]; exact h.mem.ret i hi)]
    rfl
  · refine (h1.regs .rsp (.ptr 0 216) (by decide +kernel)).trans ?_
    have e : (Sym.ptr 0 216).eval (wenv st.data [(x.B, 216)] [] 0) = rspOf x.m0 - BitVec.ofNat 64 208 + (BitVec.ofNat 64 208 + 8#64) := rfl
    rw [e, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · have key : ∀ p ∈ ([(160, .rbx), (168, .r12), (176, .r13), (184, .r14), (192, .r15), (200, .rbp)] : List (Nat × Reg64)), s.data.regs.get64 p.2 = x.m0.regs.get64 p.2 := by
      intro p hp'
      have : w176.S0.reg p.2 = some (.load 0 p.1 8) := by revert p; decide +kernel
      refine (h1.regs p.2 _ this).trans (h.mem.load (v := reg x.m0 p.2) ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ctx.base]
    have : ∃ p ∈ ([(160, .rbx), (168, .r12), (176, .r13), (184, .r14), (192, .r15), (200, .rbp)] : List (Nat × Reg64)), p.2 = g := by
      cases g <;> revert hg <;> decide
    obtain ⟨p, h1, rfl⟩ := this
    exact key p h1
  · have same := fun q ↦ Wins.byte (q := q) W h1 (lim := []) (by decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
    exact hf.agree (fun _ _ _ _ ↦ same _) fun _ _ _ _ ↦ same _

/-- **The prologue.** -/
theorem entry_go (hx : x.Ok) (hp : Placed code k) : Eventually (x.w.tr []) (fun s ↦ AtHead x k x.start s ∧ ∀ q, x.W q → s.data.dmem.get? q = x.m0.dmem.get? q)
    ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  have hstk : ∀ q, scratchRet x.m0 x.S q → (x.m0.dmem.get? q).isSome := fun q hq ↦ by
    have h1 := hx.stk_iff.1 hq
    obtain ⟨e, h2, h3, h4⟩ := hx.B_toNat
    have lo : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (a := q) (n := x.S + 8) (by omega) (by omega)
    exact hx.stack.2.2 j hj
  have R : RegOk x.w [] x.m0.dmem (x.y.e, 8) := by
    have ho : (x.y.e, 8) ∈ x.y.objs := by simp [Lay.objs]
    obtain ⟨h1, h2⟩ := hx.lay.obj _ ho
    exact ⟨Nat.succ_pos _, hx.lay.map _ ho, h1, fun i hi ↦ .inl (h2 i hi), fun i hi ↦ (hx.fix _ (.inl (h2 i hi))).1⟩
  have W : Wins x.w [] x.m0.dmem [(x.B, 216), (x.y.e, 8)] [1] := winsAt hx (fun i hi ↦ hstk _ (hx.fr_stk hi)) (by simpa using R) fun i r hi ↦ by
    cases i with
    | zero => exact .inl (by simp)
    | succ i => cases hi
  have esp : rspOf x.m0 = x.B + BitVec.ofInt 64 208 := by
    unfold Ctx.B
    rw [show BitVec.ofInt 64 208 = BitVec.ofNat 64 208 by decide, BitVec.sub_add_cancel]
  have e10 : (Sym.load 1 0 8).eval (wenv x.m0 [(x.B, 216), (x.y.e, 8)] [1] 0) = x.y.clo :=
    ldW (env := wenv x.m0 [(x.B, 216), (x.y.e, 8)] [1] 0) (b := x.y.e) rfl (hx.lay.words (x.y.e, 0, x.y.clo.toNat) (by simp [Lay.ws]))
  have esi : (Sym.reg .rsi).eval (wenv x.m0 [(x.B, 216), (x.y.e, 8)] [1] 0) = BitVec.ofNat 64 x.start := by
    show reg x.m0 .rsi = _; rw [← hx.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have edx : (Sym.reg .rdx).eval (wenv x.m0 [(x.B, 216), (x.y.e, 8)] [1] 0) = BitVec.ofNat 64 x.stop := by
    show reg x.m0 .rdx = _; rw [← hx.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine W.walk hp w0 (st := ⟨x.m0, Host.addrOf (k + 0)⟩) (ret := 0) rfl (match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨esp, hx.rdi.trans (ptr0 _).symm, trivial⟩
    trivial trivial trivial) ⟨trivial, trivial, trivial⟩ ⟨fun s ⟨_, c1, _⟩ ↦ ?_, fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  · exfalso
    have h1 := c1.1
    have hlt := hx.lt
    have hb : x.stop < 2 ^ 64 := by rw [← hx.rdx]; exact BitVec.isLt _
    simp only [SBool.eval, esi, edx, CmpOp.apply, low_W64, Bool.not_eq_true', BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1
    rw [show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)] at h1
    exact h1 hlt
  have hoff : ∀ q, ¬ scratchRet x.m0 x.S q → s.data.dmem.get? q = x.m0.dmem.get? q := fun q hq ↦ Wins.off hx W h1 (by decide +kernel) hq
  refine ⟨⟨⟨h3, h1.regs .rsp (.ptr 0 8) (by decide +kernel), h1.df.trans hx.df, ⟨fun q hq ↦ h1.kept_ro W.wf q (hstk q hq), fun q hq ↦ hoff q (hx.fix q hq).1, fun i hi ↦ ?_, fun p hp ↦ ?_⟩⟩,
    (h1.regs .r15 (.reg .rsi) (by decide +kernel)).trans esi, (h1.regs .rdi (.load 1 0 8) (by decide +kernel)).trans e10,
    h1.regs .r12 (.lit 12297829382473034411) (by decide +kernel)⟩, fun q hq ↦ hoff q (hx.wstk q hq)⟩
  · refine Wins.byte W h1 (lim := [(0, 0, 208)]) (by decide +kernel) fun p hp b n hg j _ h2 e ↦ ?_
    cases List.mem_singleton.1 hp
    cases hg
    have h2 : j < 208 := h2
    have e1 := hx.fr_at (i := 208 + i) (by omega)
    rw [e, hx.fr_at (by omega)] at e1
    omega
  · rw [List.append_nil] at hp
    simp only [Ctx.base, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stored h1 (o := 16) (v := .ptr 0 32) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 48) (v := .load 1 0 8) (by decide) (by decide +kernel) e10
    · exact stored h1 (o := 56) (v := .reg .rdx) (by decide) (by decide +kernel) edx
    · exact stored h1 (o := 160) (v := .reg .rbx) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 168) (v := .reg .r12) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 176) (v := .reg .r13) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 184) (v := .reg .r14) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 192) (v := .reg .r15) (by decide) (by decide +kernel) rfl
    · exact stored h1 (o := 200) (v := .reg .rbp) (by decide) (by decide +kernel) rfl

/-- **The claim's walk**, to its return with its groups' `BitFold`s in the output. -/
theorem claim_go (hx : x.Ok) (hp : Placed code k) (hpn : Placed Field.BitFoldNew.code kn) (hst : ∀ s, ClaimNull (foldCalls k kn) s → x.stp s) :
    x.Go (Done x) (x.y.segsN x.start (x.stop - x.start)) [] ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  have hlt := hx.lt
  refine go_run ((entry_go hx hp).monoR fun s ⟨h, hW⟩ ↦ .inr ?_)
  have := tasks_go hx hp hpn hst (End := Done x) (fun bs s h hf ↦ go_end ((epilogue hx hp h hf).monoR fun _ ↦ .inr)) (x.stop - x.start - 1) 0 [] s (by omega) h
    ⟨⟨fun _ ↦ (0, 0), rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h List.not_mem_nil⟩, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil,
      fun t ht ht' i hi ↦ by rw [hW _ ((hx.out t ht ht').2 i hi)]; exact (hx.out t ht ht').1 i hi⟩
  rwa [Nat.add_zero, show x.stop - x.start - 1 + 1 = x.stop - x.start by omega] at this

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds
