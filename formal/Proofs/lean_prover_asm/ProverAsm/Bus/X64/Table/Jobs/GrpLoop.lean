module

public import ProverAsm.Bus.X64.Table.Jobs.FoldLoop
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageClosure0Closure1
public meta import ProverAsm.Bus.X64.Table.Jobs.FoldLoop
public meta import ProverAsm.Bus.X64.Table.Jobs.TailTabs
import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::fold_and_message`: the loop over a block's groups

`grp_loop`: the loop from `.LBB358_63` adds each group's two products to the block's two sums, and ends at the block's tail.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr (StepSums.toNat_off)
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- The sum of the first `n` terms of `f`, lane by lane. -/
def accU (f : Nat → Nat → F192Unreduced) : Nat → Nat → F192Unreduced
  | 0 => fun _ ↦ ⟨0, 0, 0⟩
  | n + 1 => fun l ↦ (accU f n l).xor (f n l)

/-- Group `i`'s product of the lower rows, of the upper ones if `one`. -/
def endT (one : Bool) (fa fb : Nat → Nat → F192) (i l : Nat) : F192Unreduced :=
  mulUnreduced (if one then fb (1 + 2 * i) l else fa (1 + 2 * i) l) (if one then fb (2 + 2 * i) l else fa (2 + 2 * i) l)

/-- Group `i`'s product of the differences. -/
def slopeT (fa fb : Nat → Nat → F192) (i l : Nat) : F192Unreduced :=
  mulUnreduced ((fa (1 + 2 * i) l).add (fb (1 + 2 * i) l)) ((fa (2 + 2 * i) l).add (fb (2 + 2 * i) l))

def grpL : List (Nat × Nat) := [(56, 216), (296, 680), (1384, 1544)]
def grpCh : List Reg64 := [.rax, .rdx, .rdi, .r14]

/-- The places of `loc` that are in a register are lanes of `vl`. -/
def locIn (vl : List RegMm) : Loc → Bool
  | .vr r j => vl.any (fun q ↦ decide (q = r)) && decide (j < 8)
  | .mem _ _ => true

/-- A word of the frame is off the ranges `L`. -/
def offL (L : List (Nat × Nat)) (o : Nat) : Bool := L.all fun q ↦ decide (q.2 ≤ o) || decide (o + 8 ≤ q.1)

end

sym_walk w1115 := run code (jumpTable code) cuts 1115 (cp.S grpV)
sym_walk w1324 := run code (jumpTable code) cuts 1324 (cp.S grpV)

public section

variable {x : Cx} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} {st st' : MachineState}

theorem rdF_quiet {vl : List RegMm} (h : Quiet vl st.data st'.data) {l : Loc} (hl : locIn vl l = true) : rdF x st'.data l = rdF x st.data l := by
  cases l with
  | vr r j =>
    simp only [locIn, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hl
    obtain ⟨⟨q, hq, he⟩, hj⟩ := hl
    exact h.vec r (he ▸ hq) j hj
  | mem r o => simp only [rdF, h.mem]

theorem SumF.quiet {vl : List RegMm} (h : Quiet vl st.data st'.data) {loc : Nat → Nat → Bool → Loc} (hl : ∀ l < 8, ∀ c < 3, ∀ g, locIn vl (loc l c g) = true)
    {u : Nat → F192Unreduced} (hs : SumF x st.data loc u) : SumF x st'.data loc u := fun l h1 c h2 g ↦ (rdF_quiet h (hl l h1 c h2 g)).trans (hs l h1 c h2 g)

theorem Hi.quiet {vl : List RegMm} (h : Quiet vl st.data st'.data) (hs : Hi st.data vl) : Hi st'.data vl := fun r hr j h4 h8 ↦ (h.vec r hr j h8).trans (hs r hr j h4 h8)

/-- A stretch leaves the frame's words that are off its ranges. -/
theorem rdF_did (hD : Did x pc ch L W st st') (h : Good x) (hW : ∀ a, W a → x.O a) {r o : Nat} (ho : offL L o = true) (hf : o + 8 ≤ x.fsz + 8) :
    rdF x st'.data (.mem r o) = rdF x st.data (.mem r o) := by
  have h1 := h.rsp; have h2 := h.room
  have eb : (rspOf x.m0 - BitVec.ofNat 64 x.fsz).toNat = (rspOf x.m0).toNat - x.fsz := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  show word _ _ = word _ _
  unfold word
  rw [loadInt_congr fun i hi ↦ hD.same _ fun hn ↦ ?_]
  have e : (rspOf x.m0 - BitVec.ofNat 64 x.fsz + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - x.fsz + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), eb]
  rcases hn with hn | ⟨q, hq, hn⟩
  · refine (h.owns _ (hW _ hn)).2 ((h.scrR _).2 ?_)
    rw [e]
    omega
  · have := List.all_eq_true.1 ho q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    unfold FrR at hn
    rw [e] at hn
    omega

/-- The code's own bytes that a stretch which writes only the frame leaves. -/
theorem Did.ownF (hD : Did x pc ch L (fun _ ↦ False) st st') (h : Good x) (hL : ∀ q ∈ L, q.2 ≤ x.fsz + 8) {a : BitVec 64} (ha : x.O a) :
    st'.data.dmem.get? a = st.data.dmem.get? a := hD.own h hL ha id

theorem Vs.did {a : BitVec 64} {w : Nat} {f : Nat → Nat → F192} (hV : Vs st.data.dmem a w f) (oA : WObj x a (192 * w)) (hD : Did x pc ch L (fun _ ↦ False) st st') (h : Good x)
    (hL : ∀ q ∈ L, q.2 ≤ x.fsz + 8) : Vs st'.data.dmem a w f := fun c hc ↦ (hV c hc).of_agree fun i hi ↦ Did.ownF hD h hL ((oA.part (by decide) (by omega)).2.2 i hi)

theorem apart_part {a b : BitVec 64} {n o m : Nat} (h : Apart a n b n) (na : NoWrap a n) (nb : NoWrap b n) (hm : 0 < m) (hle : o + m ≤ n) : Apart (off a o) m (off b o) m := by
  have e1 : (off a o).toNat = a.toNat + o := StepSums.toNat_off na (by omega)
  have e2 : (off b o).toNat = b.toNat + o := StepSums.toNat_off nb (by omega)
  unfold Apart at h ⊢
  rw [e1, e2]
  omega

variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **The groups' loop** with `n` groups added: the block's two halves `lo` and `hi`, of `w = 1 + 2 m` vectors. -/
structure GrpSt (x : Cx) (k w m n : Nat) (one : Bool) (lo hi : BitVec 64) (fa fb : Nat → Nat → F192) (st : MachineState) : Prop where
  at' : AtF x k 1115 st
  rsi : reg st.data .rsi = BitVec.ofNat 64 w
  rdi : reg st.data .rdi = BitVec.ofNat 64 (1 + 2 * n)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (384 * n)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (2 ^ 64 - (m - n))
  rcx : reg st.data .rcx = if one then hi else lo
  r10 : reg st.data .r10 = off lo 544
  r13 : reg st.data .r13 = off hi 544
  hi' : Hi st.data grpV
  sA : SumF x st.data locA (accU (endT one fa fb) n)
  sB : SumF x st.data locB (accU (slopeT fa fb) n)
  vA : Vs st.data.dmem lo w fa
  vB : Vs st.data.dmem hi w fb

section
variable {w m : Nat} {one : Bool} {lo hi : BitVec 64} {fa fb : Nat → Nat → F192}

theorem grp_turn (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (hw : w = 1 + 2 * m) (oL : WObj x lo (192 * w)) (oH : WObj x hi (192 * w))
    (ap : Apart lo (192 * w) hi (192 * w)) (aL : lo.toNat % 32 = 0) (aH : hi.toNat % 32 = 0) {n : Nat} (hn : n < m) (h : GrpSt x k w m n one lo hi fa fb st) {R : MachineState → Prop}
    (next : ∀ st', n + 1 < m → Did x (Host.addrOf (k + 1115)) grpCh grpL (fun _ ↦ False) st st' → GrpSt x k w m (n + 1) one lo hi fa fb st' → Eventually tr R st')
    (last : ∀ st', n + 1 = m → Did x (Host.addrOf (k + 400)) grpCh grpL (fun _ ↦ False) st st' → Hi st'.data grpV → SumF x st'.data locA (accU (endT one fa fb) m) →
      SumF x st'.data locB (accU (slopeT fa fb) m) → Eventually tr R st') : Eventually tr R st := by
  have hg := h.at'.good
  have hwl : 192 * w ≤ 2 ^ 64 := by have := oL.1; unfold NoWrap at this; omega
  -- the bounds checks
  obtain ⟨hrg, s0⟩ := h.at'.ctl h.hi'
  let env := cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data
  have ei : (Sym.reg .rdi).eval env = BitVec.ofNat 64 (1 + 2 * n) := h.rdi
  have ei1 : (Sym.bin .add .W64 (.reg .rdi) (.lit 1)).eval env = BitVec.ofNat 64 (1 + 2 * n + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at ei ⊢
    rw [ei, BitVec.ofNat_add (1 + 2 * n) 1]
  have es : (Sym.reg .rsi).eval env = BitVec.ofNat 64 w := h.rsi
  have c1 : (SBool.not (.cmp .ult .W64 (.reg .rdi) (.reg .rsi))).eval env = false := by
    have := eval_ult ei es (by omega) (by omega)
    simp only [SBool.eval] at this ⊢
    rw [this]
    simp; omega
  have c2 : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.reg .rsi))).eval env = false := by
    have := eval_ult ei1 es (by omega) (by omega)
    simp only [SBool.eval] at this ⊢
    rw [this]
    simp; omega
  refine s0.segIf (S := w1115.S1) (j := 1121) hlift hp (hrg.inB hg) w1115 ?_ ?_ fun s1 hm hpc ↦ ?_
  · exact ⟨trivial, trivial, trivial, trivial⟩
  · refine ⟨fun hcs ↦ ?_, fun hcs ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, trivial⟩
    · exact absurd (c1.symm.trans hcs.1) (by decide)
    · exact absurd (c2.symm.trans hcs.1) (by decide)
  have q1 := s0.quiet hm rfl (by decide)
  have d1 : Did x (Host.addrOf (k + 1121)) grpCh grpL (fun _ ↦ False) st s1 := q1.did hpc fun _ hn ↦ s0.regs_same hm (by decide) (ch := [.rax]) fun h ↦ hn (by
    simp only [List.mem_singleton] at h; subst h; simp [grpCh])
  have g1 : ∀ {r}, r ≠ .rax → s1.data.regs.get64 r = st.data.regs.get64 r := fun hr ↦ s0.regs_same hm (by decide) (ch := [.rax]) (by simpa using hr)
  have h1 := h.at'.next d1 (by simp [grpCh])
  -- the group
  have hL : ∀ q ∈ grpL, q.2 ≤ x.fsz + 8 := by rw [h.at'.fsz]; decide
  have v1 := h.vA.did oL d1 hg hL
  have v2 := h.vB.did oH d1 hg hL
  have wn : ∀ a : BitVec 64, off (off a (192 * (1 + 2 * n))) 192 = off a (192 * (2 + 2 * n)) := fun a ↦ by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have ad : ∀ a : BitVec 64, off a 544 + BitVec.ofNat 64 (384 * n) = off a (192 * (1 + 2 * n)) + 352#64 := fun a ↦ by
    unfold off
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  have ad' : ∀ a : BitVec 64, a + BitVec.ofNat 64 (384 * n) = off a (192 * (1 + 2 * n)) - 192#64 := fun a ↦ by
    unfold off
    rw [show 192 * (1 + 2 * n) = 384 * n + 192 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  refine grp_step (one := one) (L := off lo (192 * (1 + 2 * n))) (H := off hi (192 * (1 + 2 * n))) hlift hp h1 (oL.part (by decide) (by omega)) (oH.part (by decide) (by omega))
    (apart_part ap oL.1 oH.1 (by decide) (by omega)) (off_al oL.1 (by omega) aL) (off_al oH.1 (by omega) aH) ?_ ?_ ?_
    (v1 _ (by omega)) (by rw [wn]; exact v1 _ (by omega)) (v2 _ (by omega)) (by rw [wn]; exact v2 _ (by omega)) (h.sA.quiet q1 (by decide)) (h.sB.quiet q1 (by decide)) (h.hi'.quiet q1)
    fun s2 d2 hi2 sA2 sB2 ↦ ?_
  · rw [show reg s1.data .rcx = _ from (g1 (by decide)).trans h.rcx, show reg s1.data .r14 = _ from (g1 (by decide)).trans h.r14, ad']
    cases one <;> rfl
  · rw [show reg s1.data .r10 = _ from (g1 (by decide)).trans h.r10, show reg s1.data .r14 = _ from (g1 (by decide)).trans h.r14, ad]
  · rw [show reg s1.data .r13 = _ from (g1 (by decide)).trans h.r13, show reg s1.data .r14 = _ from (g1 (by decide)).trans h.r14, ad]
  have d12 := (d1.trans d2 (W'' := fun _ ↦ False) fun _ h ↦ h.elim id id).mono (ch' := grpCh) (by simp) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
  have h2 := h1.next d2 (by simp)
  have g2 : ∀ {r}, r ≠ .rax → s2.data.regs.get64 r = st.data.regs.get64 r := fun hr ↦ (d2.regs _ (by simp)).trans (g1 hr)
  -- the loop's end
  obtain ⟨hrg2, t0⟩ := h2.ctl hi2
  let env2 := cp.env [(rspOf x.m0 - 2080#64, 2088)] s2.data
  have edx : reg s2.data .rdx + 1#64 = BitVec.ofNat 64 (2 ^ 64 - (m - (n + 1))) := by
    rw [show reg s2.data .rdx = _ from (g2 (by decide)).trans h.rdx, ← BitVec.ofNat_add]
    congr 1
    omega
  have c3 : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.lit 0))).eval env2 = decide (n + 1 < m) := by
    have : (Sym.bin .add .W64 (.reg .rdx) (.lit 1)).eval env2 = BitVec.ofNat 64 (2 ^ 64 - (m - (n + 1))) := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact edx
    simp only [SBool.eval, CmpOp.apply, low_W64, this]
    by_cases hl : n + 1 < m
    · simp only [hl, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      simp only [Sym.eval, BitVec.toNat_ofNat] at this
      omega
    · have : m - (n + 1) = 0 := by omega
      simp only [hl, this, decide_false, Bool.not_eq_false', beq_iff_eq]
      rfl
  by_cases hl : n + 1 < m
  · refine t0.segIf (S := w1324.S0) (j := 1115) hlift hp (hrg2.inB hg) w1324 ⟨trivial, trivial, trivial⟩ ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hcs ↦ ?_, trivial⟩ fun s3 hm3 hpc3 ↦ ?_
    · exact absurd (c3.symm.trans hcs.1) (by simp [hl])
    have q3 := t0.quiet hm3 rfl (by decide)
    have g3 : ∀ {r}, r ∉ grpCh → s3.data.regs.get64 r = st.data.regs.get64 r := fun hr ↦ (t0.regs_same hm3 (by decide) hr).trans (g2 fun h ↦ hr (h ▸ by simp [grpCh]))
    have d3 : Did x (Host.addrOf (k + 1115)) grpCh grpL (fun _ ↦ False) s2 s3 := q3.did hpc3 fun _ hn ↦ t0.regs_same hm3 (by decide) hn
    have d := (d12.trans d3 (W'' := fun _ ↦ False) fun _ h ↦ h.elim id id).mono (ch' := grpCh) (by simp) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
    refine next s3 hl d ⟨h2.next d3 (by simp [grpCh]), (g3 (by simp [grpCh])).trans h.rsi, ?_, ?_, ?_, (g3 (by simp [grpCh])).trans h.rcx, (g3 (by simp [grpCh])).trans h.r10, (g3 (by simp [grpCh])).trans h.r13,
      hi2.quiet q3, sA2.quiet q3 (by decide), sB2.quiet q3 (by decide), h.vA.did oL d hg hL, h.vB.did oH d hg hL⟩
    · refine (hm3.regs .rdi _ rfl).trans ?_
      show BinOp.apply .add .W64 2#64 (reg s2.data .rdi) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show reg s2.data .rdi = _ from (g2 (by decide)).trans h.rdi, ← BitVec.ofNat_add]
      congr 1
      omega
    · refine (hm3.regs .r14 _ rfl).trans ?_
      show BinOp.apply .add .W64 384#64 (reg s2.data .r14) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show reg s2.data .r14 = _ from (g2 (by decide)).trans h.r14, ← BitVec.ofNat_add]
      congr 1
      omega
    · refine (hm3.regs .rdx _ rfl).trans ?_
      show BinOp.apply .add .W64 (reg s2.data .rdx) 1#64 = _
      simp only [BinOp.apply, low_W64, ext_W64]
      exact edx
  · obtain rfl : m = n + 1 := by omega
    refine t0.segIf (S := w1324.S0) (j := 400) hlift hp (hrg2.inB hg) w1324 ⟨trivial, trivial, trivial⟩ ⟨fun hcs ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, trivial⟩ fun s3 hm3 hpc3 ↦ ?_
    · exact absurd (c3.symm.trans hcs.1) (by simp)
    have q3 := t0.quiet hm3 rfl (by decide)
    have d3 : Did x (Host.addrOf (k + 400)) grpCh grpL (fun _ ↦ False) s2 s3 := q3.did hpc3 fun _ hn ↦ t0.regs_same hm3 (by decide) hn
    exact last s3 rfl ((d12.trans d3 (W'' := fun _ ↦ False) fun _ h ↦ h.elim id id).mono (ch' := grpCh) (by simp) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h)
      (hi2.quiet q3) (sA2.quiet q3 (by decide)) (sB2.quiet q3 (by decide))

/-- **The loop over a block's groups.** -/
theorem grp_loop (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (hw : w = 1 + 2 * m) (oL : WObj x lo (192 * w)) (oH : WObj x hi (192 * w))
    (ap : Apart lo (192 * w) hi (192 * w)) (aL : lo.toNat % 32 = 0) (aH : hi.toNat % 32 = 0) {R : MachineState → Prop} : ∀ q n st, n + q + 1 = m → GrpSt x k w m n one lo hi fa fb st →
    (∀ st', Did x (Host.addrOf (k + 400)) grpCh grpL (fun _ ↦ False) st st' → Hi st'.data grpV → SumF x st'.data locA (accU (endT one fa fb) m) →
      SumF x st'.data locB (accU (slopeT fa fb) m) → Eventually tr R st') → Eventually tr R st := by
  intro q
  induction q with
  | zero => exact fun n st hq h cont ↦ grp_turn hlift hp hw oL oH ap aL aH (by omega) h (fun _ hl ↦ by omega) fun s _ ↦ cont s
  | succ q ih =>
    exact fun n st hq h cont ↦ grp_turn hlift hp hw oL oH ap aL aH (by omega) h (fun s1 _ d1 h1 ↦ ih (n + 1) s1 (by omega) h1 fun s2 d2 ↦
      cont s2 ((d1.trans d2 (W'' := fun _ ↦ False) fun _ h ↦ h.elim id id).mono (by simp) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h)) fun _ hl ↦ by omega

end

end

end ProverAsm.Bus.X64.Table.Fold
