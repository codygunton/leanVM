module

public import ProverAsm.Bus.X64.Table.Jobs.Block

/-!
# The job of `table_sumcheck::fold_and_message`: one block, and a task's blocks

- `Tk`: a task's numbers and addresses, which the code keeps in the frame.
- `block_step`: from `.LBB358_49` a block is folded and its two terms are added to the accumulators.
- `block_loop`: all the blocks of a task.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- **A task**: `nb` blocks of `w = 1 + 2 m` vectors, from block `t0` on, at `lo`, `hi` of the two lower quarters and `lu`, `hu` of the upper ones; the challenge's
vector `r`, `eqr`'s slice, `at_one`'s byte and the worker's slot. -/
structure Tk where
  lo : BitVec 64
  hi : BitVec 64
  lu : BitVec 64
  hu : BitVec 64
  r : BitVec 64
  eP : BitVec 64
  aO : BitVec 64
  sl : BitVec 64
  w : Nat
  m : Nat
  nb : Nat
  t0 : Nat
  el : Nat
  one : Bool

/-- The task's words in the frame, by their offset. -/
def Tk.v (y : Tk) (o : Nat) : BitVec 64 :=
  if o = 8 then y.lo else if o = 0 then y.hi else if o = 40 then y.lu else if o = 32 then y.hu else if o = 24 then BitVec.ofNat 64 y.el
  else if o = 224 then BitVec.ofNat 64 (2 ^ 64 - y.m) else if o = 232 then BitVec.ofNat 64 (192 * y.w) else if o = 240 then BitVec.ofNat 64 y.m
  else if o = 248 then y.aO else if o = 256 then y.eP else if o = 264 then BitVec.ofNat 64 y.nb else BitVec.ofNat 64 y.t0

def tkO : List Nat := [0, 8, 24, 32, 40, 224, 232, 240, 248, 256, 264, 272]

/-- What a block writes of the frame. -/
def blkL : List (Nat × Nat) := [(56, 216), (288, 296), (296, 2024)]
def blkCh : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r10, .r11, .r12, .r13, .r14]

/-- The bytes of block `kk`'s own two halves, and of the accumulators in the slot. -/
def Tk.W (y : Tk) (kk : Nat) (q : BitVec 64) : Prop :=
  InRange (off y.lo (192 * (kk * y.w))) (192 * y.w) q ∨ InRange (off y.hi (192 * (kk * y.w))) (192 * y.w) q ∨ InRange (off y.sl 32) 768 q

/-- What the task's code finds: its bytes, and the memory's contents `ga`, `gb` (upper quarters), `fr` (the challenge), `fq` (`eqr`'s rows by block). -/
structure TkMem (x : Cx) (y : Tk) (ga gb : Nat → Nat → F192) (fr : Nat → F192) (fq : Nat → Nat → F192) [Kraken.Labels] : Prop where
  tbl : TblIn x
  w : y.w = 1 + 2 * y.m
  nbLt : y.nb < 2 ^ 64
  loNe : y.lo ≠ 0
  oLo : WObj x y.lo (192 * (y.nb * y.w))
  oHi : WObj x y.hi (192 * (y.nb * y.w))
  oLu : Obj x y.lu (192 * (y.nb * y.w))
  oHu : Obj x y.hu (192 * (y.nb * y.w))
  oR : Obj x y.r 192
  oO : Obj x y.aO 1
  oS : WObj x y.sl 800
  oE : ∀ kk < y.nb, Obj x (off y.eP (192 * (y.t0 + kk))) 192
  ap : Apart y.lo (192 * (y.nb * y.w)) y.hi (192 * (y.nb * y.w))
  apL : Apart y.lo (192 * (y.nb * y.w)) y.sl 800
  apH : Apart y.hi (192 * (y.nb * y.w)) y.sl 800
  aLo : y.lo.toNat % 32 = 0
  aHi : y.hi.toNat % 32 = 0
  aLu : y.lu.toNat % 32 = 0
  aHu : y.hu.toNat % 32 = 0
  aR : y.r.toNat % 32 = 0
  aS : y.sl.toNat % 32 = 0
  elLe : 8 * (y.t0 + y.nb) ≤ y.el
  elLt : y.el < 2 ^ 64
  bO : x.m0.dmem.get? y.aO = some (if y.one then 1 else 0)
  vQ : Vs x.m0.dmem y.lu (y.nb * y.w) ga
  vQ' : Vs x.m0.dmem y.hu (y.nb * y.w) gb
  vR : VecW x.m0.dmem y.r fr
  vE : ∀ kk < y.nb, EsW x.m0.dmem (off y.eP (192 * (y.t0 + kk))) (fq kk)

/-- The two halves of a block folded: column `c` of block `kk`. -/
def blkF (f g : Nat → Nat → F192) (fr : Nat → F192) (w kk c : Nat) : Nat → F192 := foldE (f (kk * w + c)) (g (kk * w + c)) fr

/-- A block's term of the first accumulator. -/
def termA (one : Bool) (FA FB : Nat → Nat → F192) (m : Nat) (fq : Nat → F192) (l : Nat) : F192Unreduced :=
  mulUnreduced (((if one then FB else FA) 0 l).add (accU (endT one FA FB) m l).reduce) (fq l)

/-- Of the second one. -/
def termB (FA FB : Nat → Nat → F192) (m : Nat) (fq : Nat → F192) (l : Nat) : F192Unreduced := mulUnreduced (accU (slopeT FA FB) m l).reduce (fq l)

/-- The accumulator `u` after the terms `f 0` to `f (n - 1)`. -/
def accF (u : Nat → F192Unreduced) (f : Nat → Nat → F192Unreduced) : Nat → Nat → F192Unreduced
  | 0 => u
  | n + 1 => fun l ↦ (accF u f n l).xor (f n l)

variable [Host]

/-- **At the head of block `kk`** (past the last one for `kk = nb`, at directive `i`): `fa` and `fb` what the lower quarters held at the task's start. -/
structure BlkSt (x : Cx) (k i : Nat) (y : Tk) (fa fb ga gb : Nat → Nat → F192) (fr : Nat → F192) (kk : Nat) (uA uB : Nat → F192Unreduced) (st : MachineState) : Prop where
  at' : AtF x k i st
  rsi : reg st.data .rsi = BitVec.ofNat 64 y.w
  r9 : reg st.data .r9 = y.r
  r15 : reg st.data .r15 = y.sl
  r8 : reg st.data .r8 = BitVec.ofNat 64 kk
  r10 : reg st.data .r10 = off (off y.lo (192 * (kk * y.w))) 544
  r13 : reg st.data .r13 = off (off y.hi (192 * (kk * y.w))) 544
  fr' : ∀ o ∈ tkO, FW x st.data o (y.v o)
  reads : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a
  vA : Vs st.data.dmem y.lo (y.nb * y.w) fun v ↦ if v < kk * y.w then foldE (fa v) (ga v) fr else fa v
  vB : Vs st.data.dmem y.hi (y.nb * y.w) fun v ↦ if v < kk * y.w then foldE (fb v) (gb v) fr else fb v
  sA : SumF x st.data accA uA
  sB : SumF x st.data accB uB
  pA : ProdW st.data.dmem (off y.sl 32) uA
  pB : ProdW st.data.dmem (off y.sl 416) uB

end

public section

theorem Vs.part {d : DataMem} {a : BitVec 64} {n o w : Nat} {f : Nat → Nat → F192} (h : Vs d a n f) (hle : o + w ≤ n) : Vs d (off a (192 * o)) w fun c ↦ f (o + c) := fun c hc ↦ by
  have := h (o + c) (by omega)
  rwa [show off (off a (192 * o)) (192 * c) = off a (192 * (o + c)) by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]]

/-- Part of a range. -/
theorem in_sub {a q : BitVec 64} {n o m : Nat} (h : NoWrap a n) (hm : 0 < m) (hle : o + m ≤ n) (hq : InRange (off a o) m q) : InRange a n q := by
  have e : (off a o).toNat = a.toNat + o := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off h (by omega)
  unfold NoWrap at h
  unfold InRange at hq ⊢
  rw [BitVec.toNat_sub] at hq ⊢
  rw [e] at hq
  have := q.isLt
  omega

/-- Vector `v` of another block is off block `kk`. -/
theorem blk_apart {a : BitVec 64} {n w kk v i : Nat} (h : NoWrap a (192 * n)) (hk : kk * w + w ≤ n) (hv : v < n) (ho : v < kk * w ∨ kk * w + w ≤ v) (hi : i < 192) (hw : 0 < w) :
    ¬ InRange (off a (192 * (kk * w))) (192 * w) (off a (192 * v) + BitVec.ofNat 64 i) := by
  have e1 : (off a (192 * (kk * w))).toNat = a.toNat + 192 * (kk * w) := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off h (by omega)
  have e2 := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off h (i := 192 * v + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at e2
  have e2 : (off a (192 * v) + BitVec.ofNat 64 i).toNat = a.toNat + (192 * v + i) := e2
  unfold NoWrap at h
  unfold InRange
  intro hn
  rw [BitVec.toNat_sub, e1, e2] at hn
  omega

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {y : Tk} {fa fb ga gb : Nat → Nat → F192} {fr : Nat → F192}
  {fq : Nat → Nat → F192} {uA uB : Nat → F192Unreduced}

omit [Host] in
theorem mem_ch {ch ch' : List Reg64} (h : (ch.all fun r ↦ ch'.any (· == r)) = true) {r : Reg64} (hr : r ∈ ch) : r ∈ ch' := by
  obtain ⟨q, hq, he⟩ := List.any_eq_true.1 (List.all_eq_true.1 h r hr)
  exact Reg64.eq_of_beq he ▸ hq

omit [Host] in
theorem fW_mono {L L' : List (Nat × Nat)} (h : (L.all fun q ↦ L'.any fun q' ↦ decide (q'.1 ≤ q.1) && decide (q.2 ≤ q'.2)) = true) : ∀ q ∈ L, ∃ q' ∈ L', q'.1 ≤ q.1 ∧ q.2 ≤ q'.2 := fun q hq ↦ by
  obtain ⟨q', h1, h2⟩ := List.any_eq_true.1 (List.all_eq_true.1 h q hq)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨q', h1, h2⟩

set_option maxHeartbeats 1000000 in
-- The proof follows the block's seven stretches, each with the facts that the later ones need.
/-- **One block.** -/
theorem block_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (M : TkMem x y ga gb fr fq) {kk : Nat} (hk : kk < y.nb)
    (h : BlkSt x k 835 y fa fb ga gb fr kk uA uB st) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if kk + 1 < y.nb then 835 else 89)) blkCh blkL (y.W kk) st st' →
      BlkSt x k (if kk + 1 < y.nb then 835 else 89) y fa fb ga gb fr (kk + 1)
        (fun l ↦ (uA l).xor (termA y.one (blkF fa ga fr y.w kk) (blkF fb gb fr y.w kk) y.m (fq kk) l))
        (fun l ↦ (uB l).xor (termB (blkF fa ga fr y.w kk) (blkF fb gb fr y.w kk) y.m (fq kk) l)) st' → Eventually tr R st') : Eventually tr R st := by
  have hg := h.at'.good
  have hw0 : 0 < y.w := by have := M.w; omega
  have hkn : kk * y.w + y.w ≤ y.nb * y.w := by
    have := Nat.mul_le_mul_right y.w (show kk + 1 ≤ y.nb by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hkb : 192 * (kk * y.w) + 192 * y.w ≤ 192 * (y.nb * y.w) := by omega
  generalize hlk : off y.lo (192 * (kk * y.w)) = lo at *
  generalize hhk : off y.hi (192 * (kk * y.w)) = hi at *
  have oLk : WObj x lo (192 * y.w) := hlk ▸ M.oLo.part (by omega) hkb
  have oHk : WObj x hi (192 * y.w) := hhk ▸ M.oHi.part (by omega) hkb
  have apk : Apart lo (192 * y.w) hi (192 * y.w) := hlk ▸ hhk ▸ apart_part M.ap M.oLo.1 M.oHi.1 (by omega) hkb
  have nb0 : NoWrap y.lo (192 * (y.nb * y.w)) := M.oLo.1
  have aLk : lo.toNat % 32 = 0 := by
    rw [← hlk, show (off y.lo (192 * (kk * y.w))).toNat = y.lo.toNat + 192 * (kk * y.w) from ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oLo.1 (by omega)]
    have := M.aLo; omega
  have aHk : hi.toNat % 32 = 0 := by
    rw [← hhk, show (off y.hi (192 * (kk * y.w))).toNat = y.hi.toNat + 192 * (kk * y.w) from ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oHi.1 (by omega)]
    have := M.aHi; omega
  have oLuk := M.oLu.part (o := 192 * (kk * y.w)) (m := 192 * y.w) (by omega) hkb
  have oHuk := M.oHu.part (o := 192 * (kk * y.w)) (m := 192 * y.w) (by omega) hkb
  have hMm : FoldMem x y.w lo hi (off y.lu (192 * (kk * y.w))) (off y.hu (192 * (kk * y.w))) y.r :=
    { wLt := by have := M.oLo.1; unfold NoWrap at this; have := M.oHi.1; unfold NoWrap at this; have := M.ap; unfold Apart at this; omega
      some := fun h0 ↦ M.loNe (by
        have e : (off y.lo (192 * (kk * y.w))).toNat = y.lo.toNat + 192 * (kk * y.w) := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oLo.1 (by omega)
        rw [hlk, h0] at e
        apply BitVec.eq_of_toNat_eq
        have e0 : (0 : BitVec 64).toNat = 0 := rfl
        omega)
      oLo := fun c hc ↦ oLk.part (by decide) (by omega)
      oHi := fun c hc ↦ oHk.part (by decide) (by omega)
      oLu := fun c hc ↦ oLuk.part (by decide) (by omega)
      oHu := fun c hc ↦ oHuk.part (by decide) (by omega)
      nLo := oLk.1, nHi := oHk.1, nLu := oLuk.1, nHu := oHuk.1, apart := apk, oR := M.oR, aLo := aLk, aHi := aHk
      aLu := by
        rw [show (off y.lu (192 * (kk * y.w))).toNat = y.lu.toNat + 192 * (kk * y.w) from ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oLu.1 (by omega)]
        have := M.aLu; omega
      aHu := by
        rw [show (off y.hu (192 * (kk * y.w))).toNat = y.hu.toNat + 192 * (kk * y.w) from ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off M.oHu.1 (by omega)]
        have := M.aHu; omega
      aR := M.aR }
  have f2 := h.at'.fsz
  have q10 : reg st.data .r10 = off lo 544 := h.r10.trans (by rw [hlk])
  have q13 : reg st.data .r13 = off hi 544 := h.r13.trans (by rw [hhk])
  -- the block's addresses
  refine head_step (w := y.w) (kk := kk) hlift hpl h.at' h.rsi h.r8 (h.fr' 8 (by decide)) (h.fr' 0 (by decide)) (h.fr' 40 (by decide)) (h.fr' 32 (by decide))
    fun s1 d1 a1 c1 i1 x1 t1 b1 e1 g1 ↦ ?_
  have c1 : reg s1.data .rcx = lo := c1.trans hlk
  have t1 : reg s1.data .r12 = lo := t1.trans hlk
  have a1 : reg s1.data .rax = hi := a1.trans hhk
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  have l1 : ∀ q ∈ [(288, 296)], q.2 ≤ x.fsz + 8 := by rw [f2]; decide
  have h1 := h.at'.next d1 (by simp)
  have R1 : ∀ a, x.R a → s1.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d1.read hg l1 hF ha).trans (h.reads a ha)
  have vA0 : Vs st.data.dmem lo y.w fun c ↦ fa (kk * y.w + c) := fun c hc ↦ by
    have := (Vs.part (o := kk * y.w) (w := y.w) h.vA hkn) c hc
    rw [hlk] at this
    simpa using this
  have vB0 : Vs st.data.dmem hi y.w fun c ↦ fb (kk * y.w + c) := fun c hc ↦ by
    have := (Vs.part (o := kk * y.w) (w := y.w) h.vB hkn) c hc
    rw [hhk] at this
    simpa using this
  -- its vectors folded
  refine fold_block hlift hpl M.tbl hMm (Vs.part M.vQ hkn) (Vs.part M.vQ' hkn) M.vR h1 ⟨(d1.regs _ (by simp)).trans h.rsi, a1, i1, x1, (d1.regs _ (by simp)).trans h.r9⟩ R1 t1 b1 e1
    (vA0.did oLk d1 hg l1) (vB0.did oHk d1 hg l1) fun s2 d2 vA2 vB2 ↦ ?_
  have l2 : ∀ q ∈ foldL, q.2 ≤ x.fsz + 8 := by rw [f2]; decide
  have W2 : ∀ a, InRange lo (192 * y.w) a ∨ InRange hi (192 * y.w) a → x.O a := fun a ha ↦ ha.elim (obj_in oLk) (obj_in oHk)
  have h2 := h1.next d2 (by simp [foldCh])
  have R2 : ∀ a, x.R a → s2.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d2.read hg l2 W2 ha).trans (R1 a ha)
  have F2 : ∀ o ∈ tkO, FW x s2.data o (y.v o) := fun o ho ↦ ((h.fr' o ho).did d1 hg hF (by revert o; decide) (by rw [f2]; revert o; decide)).did d2 hg W2 (by revert o; decide) (by rw [f2]; revert o; decide)
  -- `eqr`'s row
  refine one_step (t0 := y.t0) (kk := kk) (el := y.el) (one := y.one) hlift hpl h2 ((d2.regs _ (by simp [foldCh])).trans a1) ((d2.regs _ (by simp [foldCh])).trans c1) (F2 272 (by decide))
    (g1.did d2 hg W2 (by decide) (by rw [f2]; decide)) (F2 24 (by decide)) (F2 248 (by decide)) (F2 256 (by decide)) M.oO ((R2 _ (show x.R y.aO by have := M.oO.2.2 0 (by decide); simpa using this)).trans M.bO)
    (by have := M.elLe; omega) M.elLt fun s3 d3 c3 a3 x3 e3 ↦ ?_
  have l3 : ∀ q ∈ ([] : List (Nat × Nat)), q.2 ≤ x.fsz + 8 := by simp
  have h3 := h2.next d3 (by simp)
  have R3 : ∀ a, x.R a → s3.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d3.read hg l3 hF ha).trans (R2 a ha)
  have F3 : ∀ o ∈ tkO, FW x s3.data o (y.v o) := fun o ho ↦ (F2 o ho).did d3 hg hF (by revert o; decide) (by rw [f2]; revert o; decide)
  have g3 : ∀ {r}, r ∉ ([.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r11, .r12, .r14] : List Reg64) → s3.data.regs.get64 r = st.data.regs.get64 r := fun hr ↦
    (d3.regs _ fun hn ↦ hr (mem_ch (by decide) hn)).trans ((d2.regs _ fun hn ↦ hr (mem_ch (by decide) hn)).trans (d1.regs _ fun hn ↦ hr (mem_ch (by decide) hn)))
  have cA3 := ((h.sA.did d1 hg hF (by rw [f2]; decide)).did d2 hg W2 (by rw [f2]; decide)).did d3 hg hF (by rw [f2]; decide)
  have cB3 := ((h.sB.did d1 hg hF (by rw [f2]; decide)).did d2 hg W2 (by rw [f2]; decide)).did d3 hg hF (by rw [f2]; decide)
  have vA3 := vA2.did oLk d3 hg l3
  have vB3 := vB2.did oHk d3 hg l3
  -- from the block's tail on
  have tail : ∀ s5, Did x (Host.addrOf (k + 400)) [.rax, .rdx, .rdi, .r14] [(56, 216), (296, 872), (1384, 1544), (1832, 2024)] (fun _ ↦ False) s3 s5 → EqF x s5.data (fq kk) →
      SumF x s5.data locA (accU (endT y.one (blkF fa ga fr y.w kk) (blkF fb gb fr y.w kk)) y.m) → SumF x s5.data locB (accU (slopeT (blkF fa ga fr y.w kk) (blkF fb gb fr y.w kk)) y.m) →
      Hi s5.data grpV → Eventually tr R s5 := by
    intro s5 d5 q5 sA5 sB5 hi5
    have l5 : ∀ q ∈ [(56, 216), (296, 872), (1384, 1544), (1832, 2024)], q.2 ≤ x.fsz + 8 := by rw [f2]; decide
    have h5 := h3.next d5 (by simp)
    have R5 : ∀ a, x.R a → s5.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (d5.read hg l5 hF ha).trans (R3 a ha)
    have vA5 := vA3.did oLk d5 hg l5
    have vB5 := vB3.did oHk d5 hg l5
    have a0 : ∀ a : BitVec 64, off a (192 * 0) = a := fun a ↦ by simp [off]
    refine tail_step (E := if y.one then hi else lo) (f0 := (if y.one then blkF fb gb fr y.w kk else blkF fa ga fr y.w kk) 0) hlift hpl h5 M.tbl R5 ?_ ?_ ((d5.regs _ (by simp)).trans c3) ?_ q5 sA5 sB5
      (cA3.did d5 hg hF (by rw [f2]; decide)) (cB3.did d5 hg hF (by rw [f2]; decide)) hi5 fun s6 d6 hi6 sA6 sB6 ↦ ?_
    · cases y.one
      · have := oLk.part (o := 0) (m := 192) (by decide) (by omega)
        rwa [show off lo 0 = lo by simp [off]] at this
      · have := oHk.part (o := 0) (m := 192) (by decide) (by omega)
        rwa [show off hi 0 = hi by simp [off]] at this
    · cases y.one
      · exact aLk
      · exact aHk
    · cases y.one
      · have := vA5 0 hw0
        rwa [a0] at this
      · have := vB5 0 hw0
        rwa [a0] at this
    have l6 : ∀ q ∈ [(56, 216), (296, 2008)], q.2 ≤ x.fsz + 8 := by rw [f2]; decide
    have h6 := h5.next d6 (by simp)
    have g6 : ∀ {r}, r ∉ ([.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r11, .r12, .r14] : List Reg64) → s6.data.regs.get64 r = st.data.regs.get64 r := fun hr ↦
      (d6.regs _ (by simp)).trans ((d5.regs _ fun hn ↦ hr (mem_ch (by decide) hn)).trans (g3 hr))
    have F6 : ∀ o ∈ [232, 264], FW x s6.data o (y.v o) := fun o ho ↦ ((F3 o (by revert o; decide)).did d5 hg hF (by revert o; decide) (by rw [f2]; revert o; decide)).did d6 hg hF (by revert o; decide)
      (by rw [f2]; revert o; decide)
    refine store_step (kk := kk) (nb := y.nb) (w := y.w) (sl := y.sl) (a10 := off lo 544) (a13 := off hi 544) hlift hpl h6 ((g6 (by simp)).trans h.r15) M.oS M.aS
      ((d6.regs _ (by simp)).trans ((d5.regs _ (by simp)).trans e3)) ((g6 (by simp)).trans q10) ((g6 (by simp)).trans q13) (F6 264 (by decide)) (F6 232 (by decide)) hk M.nbLt sA6 sB6 hi6
      fun s7 d7 e7 t7 u7 sA7 sB7 pA7 pB7 ↦ ?_
    have hS : ∀ q, InRange (off y.sl 32) 768 q → InRange y.sl 800 q := fun q ↦ in_sub M.oS.1 (by decide) (by decide)
    have D : Did x (Host.addrOf (k + if kk + 1 < y.nb then 835 else 89)) blkCh blkL (y.W kk) st s7 := by
      have e1 := d1.mono (ch' := blkCh) (L' := blkL) (W' := y.W kk) (by simp [blkCh]) (fW_mono (by decide)) fun _ h ↦ h.elim
      have e2 := d2.mono (ch' := blkCh) (L' := blkL) (W' := y.W kk) (by simp [blkCh, foldCh]) (fW_mono (by decide)) fun _ ha ↦ by
        unfold Tk.W
        rw [hlk, hhk]
        exact ha.imp_right .inl
      have e3 := d3.mono (ch' := blkCh) (L' := blkL) (W' := y.W kk) (by simp [blkCh]) (fW_mono (by decide)) fun _ h ↦ h.elim
      have e5 := d5.mono (ch' := blkCh) (L' := blkL) (W' := y.W kk) (by simp [blkCh]) (fW_mono (by decide)) fun _ h ↦ h.elim
      have e6 := d6.mono (ch' := blkCh) (L' := blkL) (W' := y.W kk) (by simp) (fW_mono (by decide)) fun _ h ↦ h.elim
      have e7 := d7.mono (ch' := blkCh) (L' := blkL) (W' := y.W kk) (by simp [blkCh]) (fW_mono (by decide)) fun _ ha ↦ .inr (.inr ha)
      have j : ∀ a, y.W kk a ∨ y.W kk a → y.W kk a := fun a ha ↦ ha.elim id id
      exact (((((e1.trans e2 j).trans e3 j).trans e5 j).trans e6 j).trans e7 j).mono (by simp) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
    have lD : ∀ q ∈ blkL, q.2 ≤ x.fsz + 8 := by rw [f2]; decide
    have WD : ∀ a, y.W kk a → x.O a := fun a ha ↦ by
      unfold Tk.W at ha
      rw [hlk, hhk] at ha
      exact ha.elim (obj_in oLk) fun ha ↦ ha.elim (obj_in oHk) fun ha ↦ obj_in M.oS (hS a ha)
    have l7 : ∀ q ∈ [(1544, 1800)], q.2 ≤ x.fsz + 8 := by rw [f2]; decide
    have W7 : ∀ a, InRange (off y.sl 32) 768 a → x.O a := fun a ha ↦ obj_in M.oS (hS a ha)
    have inLo : ∀ q, InRange lo (192 * y.w) q → InRange y.lo (192 * (y.nb * y.w)) q := fun q hq ↦ in_sub M.oLo.1 (by omega) hkb (hlk ▸ hq)
    have inHi : ∀ q, InRange hi (192 * y.w) q → InRange y.hi (192 * (y.nb * y.w)) q := fun q hq ↦ in_sub M.oHi.1 (by omega) hkb (hhk ▸ hq)
    have vA7 : Vs s7.data.dmem lo y.w (blkF fa ga fr y.w kk) := fun c hc ↦ ((vA5.did oLk d6 hg l6) c hc).of_agree fun i hi' ↦ d7.own hg l7 ((oLk.part (by decide) (by omega)).2.2 i hi') fun hn ↦
      apart_not M.apL (inLo _ (in_part oLk.1 hc (ProverAsm.Runtime.inRange_ofNat hi' (by decide)))) (hS _ hn) M.oS.1 M.oLo.1
    have vB7 : Vs s7.data.dmem hi y.w (blkF fb gb fr y.w kk) := fun c hc ↦ ((vB5.did oHk d6 hg l6) c hc).of_agree fun i hi' ↦ d7.own hg l7 ((oHk.part (by decide) (by omega)).2.2 i hi') fun hn ↦
      apart_not M.apH (inHi _ (in_part oHk.1 hc (ProverAsm.Runtime.inRange_ofNat hi' (by decide)))) (hS _ hn) M.oS.1 M.oHi.1
    have all : ∀ {a b sl' : BitVec 64} {f g : Nat → Nat → F192}, WObj x a (192 * (y.nb * y.w)) → (∀ v < y.nb * y.w, (v < kk * y.w ∨ kk * y.w + y.w ≤ v) → ∀ i < 192, ¬ y.W kk (off a (192 * v) + BitVec.ofNat 64 i)) →
        Vs st.data.dmem a (y.nb * y.w) (fun v ↦ if v < kk * y.w then foldE (f v) (g v) fr else f v) → Vs s7.data.dmem (off a (192 * (kk * y.w))) y.w (blkF f g fr y.w kk) →
        Vs s7.data.dmem a (y.nb * y.w) fun v ↦ if v < (kk + 1) * y.w then foldE (f v) (g v) fr else f v := by
      intro a _ _ f g oA hn h0 h1 v hv
      have e : (kk + 1) * y.w = kk * y.w + y.w := by rw [Nat.add_mul, Nat.one_mul]
      by_cases hin : kk * y.w ≤ v ∧ v < kk * y.w + y.w
      · have := h1 (v - kk * y.w) (by omega)
        rw [show off (off a (192 * (kk * y.w))) (192 * (v - kk * y.w)) = off a (192 * v) by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]; congr 3; omega] at this
        unfold blkF at this
        rw [show kk * y.w + (v - kk * y.w) = v by omega] at this
        simpa [e, hin.2] using this
      · have ho : v < kk * y.w ∨ kk * y.w + y.w ≤ v := by omega
        have := (h0 v hv).of_agree fun i hi' ↦ D.own hg lD ((oA.part (by decide) (by omega)).2.2 i hi') (hn v hv ho i hi')
        rcases ho with ho | ho
        · simpa [ho, show v < (kk + 1) * y.w by omega] using this
        · simpa [show ¬ v < kk * y.w by omega, show ¬ v < (kk + 1) * y.w by omega] using this
    have ad : ∀ a : BitVec 64, off (off (off a (192 * (kk * y.w))) 544) (192 * y.w) = off (off a (192 * ((kk + 1) * y.w))) 544 := fun a ↦ by
      unfold off
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul]
      congr 2
      omega
    refine cont s7 D ⟨h6.next d7 (by simp), (D.regs _ (by simp [blkCh])).trans h.rsi, (D.regs _ (by simp [blkCh])).trans h.r9, (D.regs _ (by simp [blkCh])).trans h.r15, e7,
      t7.trans (by rw [← hlk, ad]), u7.trans (by rw [← hhk, ad]), fun o ho ↦ (h.fr' o ho).did D hg WD (by revert o; decide) (by rw [f2]; revert o; decide),
      fun a ha ↦ (D.read hg lD WD ha).trans (h.reads a ha), all (b := 0) (sl' := 0) M.oLo ?_ h.vA (hlk ▸ vA7), all (b := 0) (sl' := 0) M.oHi ?_ h.vB (hhk ▸ vB7), ?_, ?_, ?_, ?_⟩
    · intro v hv ho i hi' hn
      have hin : InRange y.lo (192 * (y.nb * y.w)) (off y.lo (192 * v) + BitVec.ofNat 64 i) := in_part M.oLo.1 hv (ProverAsm.Runtime.inRange_ofNat hi' (by decide))
      rcases hn with hn | hn | hn
      · exact blk_apart M.oLo.1 hkn hv ho hi' hw0 hn
      · exact apart_not M.ap hin (inHi _ (hhk ▸ hn)) M.oHi.1 M.oLo.1
      · exact apart_not M.apL hin (hS _ hn) M.oS.1 M.oLo.1
    · intro v hv ho i hi' hn
      have hin : InRange y.hi (192 * (y.nb * y.w)) (off y.hi (192 * v) + BitVec.ofNat 64 i) := in_part M.oHi.1 hv (ProverAsm.Runtime.inRange_ofNat hi' (by decide))
      rcases hn with hn | hn | hn
      · exact apart_not M.ap (inLo _ (hlk ▸ hn)) hin M.oHi.1 M.oLo.1
      · exact blk_apart M.oHi.1 hkn hv ho hi' hw0 hn
      · exact apart_not M.apH hin (hS _ hn) M.oS.1 M.oHi.1
    · exact sA7
    · exact sB7
    · exact pA7
    · exact pB7
  -- the sums
  have m64 : y.m < 2 ^ 64 := by have := hMm.wLt; have := M.w; omega
  refine eq_step (m := y.m) (eA := off y.eP (192 * (y.t0 + kk))) (v := BitVec.ofNat 64 (2 ^ 64 - y.m)) (fq := fq kk) hlift hpl h3 ?_ (M.oE kk hk) (fun l hl c hc ↦ (M.vE kk hk l hl c hc).of_agree fun t ht ↦
    R3 _ ((M.oE kk hk).2.2 _ (by omega))) (F3 240 (by decide)) m64 (F3 224 (by decide)) (fun s4 h0 d4 q4 sA4 sB4 hi4 ↦ ?_) fun s4 h0 d4 q4 sA4 sB4 hi4 i4 j4 x4 ↦ ?_
  · rw [show reg s3.data .rdx = y.eP from x3, show reg s3.data .rax = _ from a3, show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul]
    unfold off
    congr 2
    omega
  · have z : ∀ f, accU f y.m = zeroU := fun f ↦ by rw [h0]; rfl
    exact tail s4 (d4.mono (by simp) (fW_mono (by decide)) fun _ h ↦ h) q4 (by rw [z]; exact sA4) (by rw [z]; exact sB4) hi4
  · have l4 : ∀ q ∈ [(56, 216), (296, 872), (1832, 2024)], q.2 ≤ x.fsz + 8 := by rw [f2]; decide
    refine grp_loop (one := y.one) (w := y.w) (m := y.m) (fa := blkF fa ga fr y.w kk) (fb := blkF fb gb fr y.w kk) hlift hpl M.w oLk oHk apk aLk aHk (y.m - 1) 0 s4 (by omega)
      ⟨h3.next d4 (by simp), (d4.regs _ (by simp)).trans ((g3 (by simp)).trans h.rsi), i4, j4, x4, (d4.regs _ (by simp)).trans c3, (d4.regs _ (by simp)).trans ((g3 (by simp)).trans q10),
        (d4.regs _ (by simp)).trans ((g3 (by simp)).trans q13), hi4, sA4, sB4, vA3.did oLk d4 hg l4, vB3.did oHk d4 hg l4⟩ fun s5 d5 hi5 sA5 sB5 ↦ ?_
    have j : ∀ a : BitVec 64, False ∨ False → False := fun a ha ↦ ha.elim id id
    refine tail s5 (((d4.mono (ch' := [.rax, .rdx, .rdi, .r14]) (L' := [(56, 216), (296, 872), (1384, 1544), (1832, 2024)]) (W' := fun _ ↦ False) (by simp) (fW_mono (by decide)) fun _ h ↦ h).trans
      (d5.mono (ch' := [.rax, .rdx, .rdi, .r14]) (L' := [(56, 216), (296, 872), (1384, 1544), (1832, 2024)]) (W' := fun _ ↦ False) (by simp [grpCh]) (fW_mono (by decide)) fun _ h ↦ h) j).mono (by simp)
      (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h) (q4.did d5 hg hF f2 (by decide)) sA5 sB5 hi5

/-- The bytes that a task writes: its blocks' halves, and the accumulators. -/
@[expose] def Tk.WT (y : Tk) (q : BitVec 64) : Prop := InRange y.lo (192 * (y.nb * y.w)) q ∨ InRange y.hi (192 * (y.nb * y.w)) q ∨ InRange (off y.sl 32) 768 q

/-- The blocks' terms of the two accumulators. -/
@[expose] def Tk.tA (y : Tk) (fa fb ga gb : Nat → Nat → F192) (fr : Nat → F192) (fq : Nat → Nat → F192) (kk : Nat) : Nat → F192Unreduced :=
  termA y.one (blkF fa ga fr y.w kk) (blkF fb gb fr y.w kk) y.m (fq kk)
@[expose] def Tk.tB (y : Tk) (fa fb ga gb : Nat → Nat → F192) (fr : Nat → F192) (fq : Nat → Nat → F192) (kk : Nat) : Nat → F192Unreduced :=
  termB (blkF fa ga fr y.w kk) (blkF fb gb fr y.w kk) y.m (fq kk)

omit [Host] in
theorem TkMem.sub [Kraken.Labels] (M : TkMem x y ga gb fr fq) {kk : Nat} (hk : kk < y.nb) (q : BitVec 64) (hq : y.W kk q) : y.WT q := by
  have hw0 : 0 < y.w := by have := M.w; omega
  have hkn : kk * y.w + y.w ≤ y.nb * y.w := by
    have := Nat.mul_le_mul_right y.w (show kk + 1 ≤ y.nb by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  exact hq.imp (in_sub M.oLo.1 (by omega) (by omega)) fun hq ↦ hq.imp_left (in_sub M.oHi.1 (by omega) (by omega))

/-- **A task's blocks.** -/
theorem block_loop (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) (M : TkMem x y ga gb fr fq) {R : MachineState → Prop} : ∀ q kk st, kk + q + 1 = y.nb →
    BlkSt x k 835 y fa fb ga gb fr kk (accF uA (y.tA fa fb ga gb fr fq) kk) (accF uB (y.tB fa fb ga gb fr fq) kk) st →
    (∀ st', Did x (Host.addrOf (k + 89)) blkCh blkL y.WT st st' →
      BlkSt x k 89 y fa fb ga gb fr y.nb (accF uA (y.tA fa fb ga gb fr fq) y.nb) (accF uB (y.tB fa fb ga gb fr fq) y.nb) st' → Eventually tr R st') → Eventually tr R st := by
  intro q
  induction q with
  | zero =>
    intro kk st hq h cont
    refine block_step hlift hpl M (by omega) h fun s d b ↦ ?_
    simp only [show ¬ kk + 1 < y.nb by omega, ite_false] at d b
    have b' : ∀ n, n = kk + 1 → BlkSt x k 89 y fa fb ga gb fr n (accF uA (y.tA fa fb ga gb fr fq) n) (accF uB (y.tB fa fb ga gb fr fq) n) s := by
      rintro _ rfl
      exact b
    exact cont s (d.mono (fun _ h ↦ h) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) (M.sub (by omega))) (b' _ (by omega))
  | succ q ih =>
    intro kk st hq h cont
    refine block_step hlift hpl M (by omega) h fun s d b ↦ ?_
    simp only [show kk + 1 < y.nb by omega, ite_true] at d b
    exact ih (kk + 1) s (by omega) b fun s2 d2 b2 ↦ cont s2 (((d.mono (fun _ h ↦ h) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) (M.sub (by omega))).trans d2
      (W'' := y.WT) fun _ h ↦ h.elim id id).mono (by simp) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h) b2

end

end ProverAsm.Bus.X64.Table.Fold
