module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.FoldJob
public import ProverX64V3Clmul.KeccakGkr.OpenFn.EndWalks
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.EndWalks
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.FoldJob
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# `open`: from the folds to the step sums' dispatch (x86-64)

After the folds the code makes the sums' buffer, `24` zero bytes for each step: `malloc`, `memset` of all but the last element, which it writes itself. Then it makes the job's words, and divides the steps into chunks of
`512` for the dispatch's head (directive `559`).

- `FoldD`: the groups, their slots and their folds, in the run's blocks; `SumS`: what the code keeps from the folds to the frees;
- `sum_alloc` (`431` to `451`), `sum_zero` (`451` to `465`), `sum_words` (`465` to the division), `sum_count` (to `559`); `sums_head`: all of them.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt FoldAt)
open ProverX64V3Clmul.KeccakGkr.OpenFolds (Lay)
open ProverAsm.Model.KeccakGkr (slotsUpto splitGroups)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **The groups of the weighted slots and their folds** in the memory `d`, in the three vectors. -/
structure FoldD [Kraken.Labels] (c : OCall) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (d : DataMem) : Prop where
  cap : ho.cap = BitVec.ofNat 64 gs.length
  split : splitGroups c.sl.length c.sl = gs
  join : gs.flatten = c.sl
  le : gs.length ≤ c.sl.length
  capS : c.sl.length ≤ hs.cap.toNat ∧ hs.cap.toNat ≤ 64
  capG : gs.length ≤ hd.cap.toNat
  grp : GrpAt d hs.ptr hd.ptr gs
  vals : Arr 8 d hs.ptr c.sl.length fun j ↦ c.sl.getD j 0
  fold : ∀ t < gs.length, FoldAt d ((foldY c inP hs hd ho gs).outA t) ((foldY c inP hs hd ho gs).row t) (tn t).1 (tn t).2

/-- The blocks of the folds and of the three vectors. -/
abbrev sumBl (c : OCall) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) : List Region := foldNb (foldY c inP hs hd ho gs) tn ++ foldBlk hs hd ho

/-- The frame's words on the three vectors, and `IN_TASK`'s address. -/
def sumWs [Kraken.Labels] (c : OCall) (hs hd ho : VecHdr) (n : Nat) : List (Nat × BitVec 64) :=
  [(32, hs.cap), (80, hs.ptr), (104, hd.cap), (112, hd.ptr), (120, BitVec.ofNat 64 n), (64, c.X.it), (512, ho.cap), (520, ho.ptr), (528, BitVec.ofNat 64 n)]

/-- **From the folds to the frees**, at directive `j`, with the blocks `bl` besides. -/
structure SumS [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (bl : List Region) (j : Nat) (σc : RtState) (st : MachineState) : Prop where
  in_ : InAt k c lines (bl ++ sumBl c inP hs hd ho tn gs) inP σc j st
  ws : FWs c st.data.dmem (sumWs c hs hd ho gs.length)
  r13 : reg st.data .r13 = c.ea
  rbp : reg st.data .rbp = c.ia
  r15 : reg st.data .r15 = c.X.it
  dat : FoldD c inP hs hd ho tn gs st.data.dmem

/-- The outputs' vector is copied. -/
def toSa0 : To where
  stop := .at 434
  regs := [(.rcx, .reg .rcx), (.r13, .reg .r13), (.rbp, .reg .rbp), (.r15, .reg .r15)]
  words := [(0, 528, .reg .rbx), (0, 512, .var 0), (0, 520, .var 1)]
  fr := [(512, 536)]
/-- To `malloc` of the sums' buffer. -/
def toSa : To where
  stop := .call "malloc" 451
  rsp := 8
  regs := [(.rdi, t24 (.var 0)), (.r14, t24 (.var 0)), (.rbx, .var 0), (.r13, .reg .r13), (.rbp, .reg .rbp), (.r15, .reg .r15)]
  words := [(0, 800, .bin .sub .W64 (.reg .rcx) (.lit 1))]
  fr := [(800, 808)]
/-- The bound, and the size is not `0`. -/
def saD : List (SBool × Bool) := [(.or (.cmp .ult .W64 (.var 0) (.bin .sub .W64 (.reg .rcx) (.lit 1))) (.cmp .eq .W64 (.var 0) (.bin .sub .W64 (.reg .rcx) (.lit 1))), false),
  (.cmp .eq .W64 (.bin .and .W64 (t24 (.var 0)) (t24 (.var 0))) (.lit 0), true)]

/-- The bound on a number of elements, less one: the code compares with it until its end. -/
abbrev limW : Nat × BitVec 64 := (800, BitVec.ofNat 64 384307168202282325)

/-- **The sums' buffer `suP` is there**, not zero yet (directive `451`). -/
structure At451 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (suP : BitVec 64) (σc : RtState) (st : MachineState) : Prop where
  s : SumS k c lines inP hs hd ho tn gs [(suP, 24 * c.n)] 451 σc st
  rax : reg st.data .rax = suP
  ne : suP ≠ 0
  rbx : reg st.data .rbx = BitVec.ofNat 64 c.n
  r14 : reg st.data .r14 = BitVec.ofNat 64 (24 * c.n)
  lim : FWs c st.data.dmem [limW]

/-- **All but the last element are zero** (directive `465`). -/
structure At465 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (suP : BitVec 64) (σc : RtState) (st : MachineState) : Prop where
  s : SumS k c lines inP hs hd ho tn gs [(suP, 24 * c.n)] 465 σc st
  rbx : reg st.data .rbx = suP
  r14 : reg st.data .r14 = BitVec.ofNat 64 (24 * c.n)
  ws : FWs c st.data.dmem [(56, suP), (144, BitVec.ofNat 64 c.n), (152, BitVec.ofNat 64 c.n), limW]
  zero : ∀ i < 24 * c.n - 24, st.data.dmem.get? (suP + BitVec.ofNat 64 i) = some 0

/-- The words of the sums' job, but those that the last steps write. -/
def sumJ0 (c : OCall) (suP : BitVec 64) : List (Nat × BitVec 64) :=
  [(56, suP), (144, BitVec.ofNat 64 c.n), (272, c.l + BitVec.ofNat 64 104), (280, c.l + BitVec.ofNat 64 512), (288, c.colP), (296, BitVec.ofNat 64 c.col.size), (304, c.l + BitVec.ofNat 64 592), (696, c.l + BitVec.ofNat 64 272),
    (192, suP), (200, BitVec.ofNat 64 512), (208, BitVec.ofNat 64 c.n), limW]
/-- All of them. -/
def sumJw (c : OCall) (suP : BitVec 64) : List (Nat × BitVec 64) := [(344, c.l + BitVec.ofNat 64 696), (352, c.l + BitVec.ofNat 64 192), (416, c.l + BitVec.ofNat 64 344)] ++ sumJ0 c suP

/-- **At the division** of the steps by `512`, at directive `j`. -/
structure AtDiv [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (suP : BitVec 64) (j : Nat) (σc : RtState) (st : MachineState) : Prop where
  s : SumS k c lines inP hs hd ho tn gs [(suP, 24 * c.n)] j σc st
  rax : reg st.data .rax = BitVec.ofNat 64 c.n
  rdx : reg st.data .rdx = 0
  rcx : reg st.data .rcx = BitVec.ofNat 64 512
  rbx : reg st.data .rbx = BitVec.ofNat 64 c.n
  ws : FWs c st.data.dmem (sumJ0 c suP)
  zero : ∀ i < 24 * c.n, st.data.dmem.get? (suP + BitVec.ofNat 64 i) = some 0

/-- **The sums' dispatch's head** (directive `559`). -/
structure At559 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (suP : BitVec 64) (σc : RtState) (st : MachineState) : Prop where
  s : SumS k c lines inP hs hd ho tn gs [(suP, 24 * c.n)] 559 σc st
  rbx : reg st.data .rbx = BitVec.ofNat 64 c.n
  r14 : reg st.data .r14 = BitVec.ofNat 64 (c.n / 512)
  jw : FWs c st.data.dmem (sumJw c suP)
  zero : ∀ i < 24 * c.n, st.data.dmem.get? (suP + BitVec.ofNat 64 i) = some 0

/-- To `memset` of all but the last element. -/
def toSb : To where
  stop := .call "memset" 465
  rsp := 8
  regs := [(.rdi, .reg .rax), (.rsi, .lit 0), (.rdx, .bin .add .W64 (.reg .r14) (.lit 18446744073709551592)), (.rbx, .reg .rax), (.r14, .reg .r14), (.r13, .reg .r13), (.rbp, .reg .rbp), (.r15, .reg .r15)]
  words := [(0, 56, .reg .rax), (0, 144, .reg .rbx), (0, 152, .reg .rbx)]
  fr := [(56, 64), (144, 160)]
def sbD : List (SBool × Bool) := [(.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0), true), (.cmp .ult .W64 (.reg .rbx) (.lit 2), true)]

/-- The chunks' length. -/
def chS : Sym := .ite (.cmp .ult .W64 (.var 1) (.lit 512)) (.var 1) (.lit 512)
/-- The last element is `0` and the job's words are there; to the division at `j`. -/
def toSc (j : Nat) (b : Bool) : To where
  stop := .stuck j
  regs := [(.rax, .var 5), (.rdx, .lit 0), (.rcx, chS), (.rbx, .var 0), (.r13, .reg .r13), (.rbp, .reg .rbp), (.r15, .reg .r15)]
  words := [(1, 0, .lit 0), (1, 8, .lit 0), (1, 16, .lit 0), (0, 272, .ptr 0 104), (0, 280, .ptr 0 512), (0, 288, .var 2), (0, 296, .var 3), (0, 304, .ptr 0 592), (0, 696, .ptr 0 272), (0, 192, .var 4), (0, 200, chS), (0, 208, .var 5)]
  fr := [(272, 312), (696, 704), (192, 216)]
  hp := [(1, [(0, 24)])]
  conds := [(.cmp .eq .W64 (.bin .shr .W64 (.var 5) (.lit 32)) (.lit 0), b)]
def scS : SState := withB [] (withV [] (vS [24] [] ((.rsp, .ptr 0 16) :: []) [⟨0, 152, 8, .var 0⟩, ⟨0, 592, 8, .var 1⟩, ⟨0, 480, 8, .var 2⟩, ⟨0, 128, 8, .var 3⟩, ⟨0, 56, 8, .var 4⟩, ⟨0, 144, 8, .var 5⟩] []
  [(.bin .add .W64 (.lit 18446744073709551592) (.bin .add .W64 (.reg .rbx) (.reg .r14)), 1, 0)]))

/-- The chunks' number, rounded up. -/
def cnS (q : Sym) : Sym := .bin .sub .W64 (.bin .sub .W64 q (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))
/-- To the dispatch's head. -/
def toSd (q : Sym) : To where
  stop := .at 559
  regs := [(.r14, cnS q), (.rbx, .reg .rbx), (.r13, .reg .r13), (.rbp, .reg .rbp), (.r15, .reg .r15)]
  words := [(0, 344, .ptr 0 696), (0, 352, .ptr 0 192), (0, 416, .ptr 0 344)]
  fr := [(344, 360), (416, 424)]

end

public section

theorem okSa0 : walkOk [434] 431 (withB [frAl] (withV [] (vS [] [] ((.rsp, .ptr 0 16) :: []) [⟨0, 272, 8, .var 0⟩, ⟨0, 280, 8, .var 1⟩]))) [] [toSa0] = true := by decide +kernel
theorem okSa : walkOk [440, 499] 434 (libS "malloc" [fwV 592 0]) saD [toSa] = true := by decide +kernel
theorem okSae : walkOk [] 451 (vS [] [] ((.rsp, .ptr 0 16) :: (.rax, .lit 0) :: []) []) [] [toErr 444 8] = true := by decide +kernel
theorem okSb : walkOk [507, 3757] 451 (libS "memset") sbD [toSb] = true := by decide +kernel
theorem okSc : walkOk [3302] 465 scS [(.cmp .eq .W64 (.bin .and .W64 (.var 1) (.var 1)) (.lit 0), true)] [toSc 543 false, toSc 548 true] = true := by decide +kernel
theorem okSd : walkOk [559] 544 (withB [] (withV [] (vS [] [] ((.rsp, .ptr 0 16) :: []) []))) [] [toSd (.reg .rax)] = true := by decide +kernel
theorem okSd2 : walkOk [559] 549 (withB [] (withV [] (vS [] [] ((.rsp, .ptr 0 16) :: []) []))) [] [toSd (.un .trunc .W32 (.reg .rax))] = true := by decide +kernel
theorem call450 : (450, some "malloc@GOTPCREL") ∈ callsIn openCode 0 openCode.length := by decide +kernel

theorem div543 : openCode[543]? = some (divDir .W64 .rcx) := by decide +kernel
theorem div548 : openCode[548]? = some (divDir .W32 .rcx) := by decide +kernel

/-! ## Numbers -/

theorem neg24 (s y : BitVec 64) : BitVec.ofNat 64 18446744073709551592 + (s + (y + BitVec.ofNat 64 24)) = s + y := by bv_omega
theorem sub_all (x : BitVec 64) : x - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = x := by bv_omega
theorem low32 {n : Nat} (h : n < 2 ^ 32) : (low .W32 (BitVec.ofNat 64 n)).toNat = n := by
  show (BitVec.setWidth 32 (BitVec.ofNat 64 n)).toNat = n
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]
theorem trunc32 {n : Nat} (h : n < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n))).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

section
variable [Host] {k S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {st : MachineState} {inP suP : BitVec 64} {hs hd ho : VecHdr} {gs : List (List Nat)} {tn : Nat → BitVec 64 × BitVec 64}

/-- The steps' number. -/
theorem OEntry.n_ge (he : OEntry c) : 512 ∣ c.n ∧ 512 ≤ c.n ∧ c.n < 2 ^ 56 := by
  have h9 : 9 ≤ c.nv := Nat.add_le_add_right he.facts.steps 4
  have h := he.nv_lt
  exact ⟨Nat.pow_dvd_pow 2 h9, Nat.pow_le_pow_right (by decide : 0 < 2) h9, Nat.pow_lt_pow_right (by decide : 1 < 2) h⟩

omit [Host] in
/-- **The folds' data in a memory** that has the blocks' bytes. -/
theorem FoldD.agree [Kraken.Labels] {d d' : DataMem} (h : FoldD c inP hs hd ho tn gs d) (hb : BlSame (sumBl c inP hs hd ho tn gs) d d') : FoldD c inP hs hd ho tn gs d' :=
  { h with
    grp := h.grp.agree (vec_agree (hb.sub fun _ h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))) (Nat.mul_le_mul_left _ h.capG))
    vals := h.vals.agree (vec_agree (hb.sub fun _ h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))) (Nat.mul_le_mul_left _ h.capS.1))
    fold := fun t ht ↦ by
      have hz : (foldY c inP hs hd ho gs).gs.length = gs.length := List.length_map _
      have hm : ∀ b ∈ [(foldY c inP hs hd ho gs).tB t (tn t).1, (foldY c inP hs hd ho gs).nB t (tn t).2], b ∈ sumBl c inP hs hd ho tn gs := fun b hb ↦
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by rw [hz]; exact ht), hb⟩)
      have hcp : ho.cap.toNat = gs.length := by rw [h.cap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.le (Nat.lt_of_le_of_lt (Nat.le_trans h.capS.1 h.capS.2) (by decide)))]
      refine OpenFolds.foldAt_move (h.fold t ht) (fun i hi ↦ ?_) (fun i hi ↦ hb _ (hm _ (List.mem_cons_self ..)) _ (inRange_of_lt _ hi)) fun i hi ↦ hb _ (hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _ (inRange_of_lt _ hi)
      have := vec_agree (h := ho) (n := 56) (m := 56 * gs.length) (hb.sub fun _ h ↦ List.mem_append_right _ (List.mem_append_left _ h)) (by rw [hcp]) (56 * t + i) (by omega)
      show _ = _
      rw [show (foldY c inP hs hd ho gs).outA t = ho.ptr + BitVec.ofNat 64 (56 * t) from rfl, Prove.add_add_ofNat]
      exact this }

/-- **Across a stretch** that leaves the folds and the weights alone. -/
theorem SumS.keep (he : OEntry c) {lines' : Nat → BitVec 64 × Nat} {bl bl' : List Region} {σ' : RtState} {st' : MachineState} {j j' : Nat} (h : SumS k c lines inP hs hd ho tn gs bl j σc st) {rs : List Reg64} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop}
    (K : Ke c rs dr G D σc σ' st st') (hr : ∀ r ∈ [Reg64.r13, .rbp, .r15], r ∈ rs) (H : AtL k c lines' ((bl' ++ sumBl c inP hs hd ho tn gs) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σ' j' st')
    (hD : ∀ b ∈ sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken, ∀ q, InRange b.1 b.2 q → ¬G q ∧ ¬D q)
    (ho1 : (((inWs c inP).map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && dr.all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl)
    (ho2 : (((sumWs c hs hd ho gs.length).map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && dr.all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl) : SumS k c lines' inP hs hd ho tn gs bl' j' σ' st' where
  in_ := h.in_.keep he K H (fun b hb ↦ hD b (List.mem_append_right _ hb)) ho1
  ws := K.fw h.ws ho2
  r13 := (K.regs .r13 (hr _ (by simp))).trans h.r13
  rbp := (K.regs .rbp (hr _ (by simp))).trans h.rbp
  r15 := (K.regs .r15 (hr _ (by simp))).trans h.r15
  dat := h.dat.agree (K.blk he h.in_.at_.run (fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)) fun b hb ↦ hD b (List.mem_append_left _ hb))

/-- **The sums' buffer**, or `malloc` is refused. -/
theorem sum_alloc (L : Lib c S) (hp : Placed code k) (he : OEntry c) (H : At431 k c lines inP hs hd ho tn gs σc st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ suP σ, At451 k c lines inP hs hd ho tn gs suP σ st') st := by
  obtain ⟨-, hn5, hn56⟩ := he.n_ge
  have F := H.s
  refine bindR (A := fun st' ↦ SumS k c lines inP hs hd ho tn gs [] 434 σc st' ∧ reg st'.data .rcx = BitVec.ofNat 64 384307168202282326) (F.in_.at_.goW hp he [] (vals [ho.cap, ho.ptr]) (known := []) (walkOk.ex okSa0) trivial rfl trivial (ap_ro (by simp)) trivial
    ⟨H.jw.get 0 rfl, H.jw.get 1 rfl, trivial⟩ trivial trivial ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W ↦ .done _ (.inl ?_), trivial⟩) fun st1 ⟨H1, hcx⟩ _ ↦ ?_
  · have K1 := W.ke (rs := [.rcx, .r13, .rbp, .r15]) rfl (by simp [toSa0])
    have hb := K1.blk he F.in_.at_.run (bl' := sumBl c inP hs hd ho tn gs) (fun b hb ↦ List.mem_append_left _ hb) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
    have hd0 : FoldD c inP hs hd ho tn gs st.data.dmem := ⟨F.cap, F.split, F.join, F.le, F.capS, F.capG, F.grp, F.vals, H.fold⟩
    refine ⟨⟨F.in_.keep he K1 (bl' := [] ++ sumBl c inP hs hd ho tn gs) H1 fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩, ?_, (K1.regs .r13 (by simp)).trans F.r13, (K1.regs .rbp (by simp)).trans F.rbp, (K1.regs .r15 (by simp)).trans H.r15, hd0.agree hb⟩,
      (K1.regs .rcx (by simp)).trans H.rcx⟩
    refine (((W.fwKeep F.ws).append (W.fwKeep H.it)).append (W.fws [(512, .var 0, ho.cap), (520, .var 1, ho.ptr), (528, .reg .rbx, BitVec.ofNat 64 gs.length)] (by simp [toSa0]) ⟨rfl, rfl, F.rbx, trivial⟩)).sub ?_
    simp [sumWs, foldWs]
  have g := H1.in_.at_.got he (f := "malloc") (by decide)
  have h24 : (t24 (.var 0)).eval (VEnv st1.data c.dc [(gotAddr "malloc", 8)] [1] (vals [BitVec.ofNat 64 c.n]) (Host.addrOf (k + 451)).toBitVec) = BitVec.ofNat 64 (24 * c.n) := t24_eval rfl
  refine H1.in_.at_.go hp he [(gotAddr "malloc", 8)] [1] (vals [BitVec.ofNat 64 c.n]) (Host.addrOf (k + 451)).toBitVec (known := []) (walkOk.ex okSa) ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, H1.in_.ws.get 8 rfl, trivial⟩ trivial
    ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st2 W2 _ ↦ ?_, trivial⟩
  · show (CmpOp.apply .ult .W64 (BitVec.ofNat 64 c.n) (BinOp.apply .sub .W64 (reg st1.data .rcx) (BitVec.ofNat 64 1)) || CmpOp.apply .eq .W64 (BitVec.ofNat 64 c.n) (BinOp.apply .sub .W64 (reg st1.data .rcx) (BitVec.ofNat 64 1))) ≠ false
    rw [hcx, show BinOp.apply .sub .W64 (BitVec.ofNat 64 384307168202282326) (BitVec.ofNat 64 1) = BitVec.ofNat 64 384307168202282325 by decide, cmp_ult_small (by omega) (by decide), decide_eq_true (by omega), Bool.true_or]
    exact fun h ↦ Bool.noConfusion h
  · dsimp only
    rw [ev_cmp, ev_bin, h24, and_self_ap, ev_lit, cmp_eq_small (by omega) (by decide), decide_eq_false (by omega)]
    exact Bool.false_ne_true
  have hlim : (Sym.bin .sub .W64 (.reg .rcx) (.lit 1)).eval (VEnv st1.data c.dc [(gotAddr "malloc", 8)] [1] (vals [BitVec.ofNat 64 c.n]) (Host.addrOf (k + 451)).toBitVec) = BitVec.ofNat 64 384307168202282325 := by
    show BinOp.apply .sub .W64 (reg st1.data .rcx) (BitVec.ofNat 64 1) = _
    rw [hcx]; decide
  have H2 := W2.call he H1.in_.at_ (ours0 rfl) (l := "malloc") (j := 451) rfl rfl
  refine H2.malloc L hp he W2.reach (n := 24 * c.n) (by rw [W2.regs (.rdi, t24 (.var 0)) (by simp [toSa]), h24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega) call450 (v := 8) (by decide) (walkOk.ex okSae) fun st3 σ3 H3 hne K3 hborn hbl hre ↦
    .done _ (.inl ⟨reg st3.data .rax, σ3, ?_, rfl, hne, (K3.regs .rbx rfl).trans (W2.regs (.rbx, .var 0) (by simp [toSa])), (K3.regs .r14 rfl).trans ((W2.regs (.r14, t24 (.var 0)) (by simp [toSa])).trans h24),
      K3.fw (W2.fws [(800, .bin .sub .W64 (.reg .rcx) (.lit 1), BitVec.ofNat 64 384307168202282325)] (by simp [toSa]) ⟨hlim, trivial⟩)⟩)
  exact H1.keep he (bl' := [(reg st3.data .rax, 24 * c.n)]) (W2.andThen rfl (rs := [.r13, .rbp, .r15]) (by simp [toSa]) (K3.ke [.r13, .rbp, .r15])) (fun _ h ↦ h) H3 fun _ _ _ _ ↦ ⟨id, id⟩

/-- **A call of `memset`** on the first `n` bytes of a block of the run. -/
theorem AtCall.memset {R : MachineState → Prop} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {j : Nat} (L : Lib c S) (he : OEntry c) (H : AtCall k c lines bl sp' pf' pv σc "memset" j st) {b : Region} {n : Nat} (hb : b ∈ bl)
    (hdi : reg st.data .rdi = b.1) (hn : (reg st.data .rdx).toNat = n) (hpos : 0 < n) (hle : n ≤ b.2)
    (cont : ∀ st', AtL k c lines bl sp' pf' pv σc j st' → Kp c σc [(0, 16)] (fun _ ↦ False) (InRange b.1 n) σc st st' → BytesAt st'.data.dmem b.1 (List.replicate n (UInt8.ofNat (reg st.data .rsi).toNat)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hnw : NoWrap b.1 b.2 := (H.run.block_reg he hb).2.2.1
  have hsub : ∀ q, InRange b.1 n q → InRange b.1 b.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hle
  refine H.run.memset L.memset L.fits he H.rsp H.df H.pc hdi hn hpos (by unfold NoWrap at hnw ⊢; omega) (dr := [(0, 16)]) (fun q hq ↦ .inr (.inr ⟨b, hb, hsub q hq⟩)) (List.mem_cons_self ..) fun st' h1 h2 h3 h4 h5 ↦
    cont st' ⟨⟨h4.rsp, h4.df, ?_, h3⟩, h1.trans H.ret⟩ ⟨h2, h4⟩ h5
  exact saved_keep' he H.run H.saved h4 fun q hq ↦ hq.elim False.elim fun hq ↦ .inl (H.run.block_off he hb (hsub q hq)).1

/-- **All but the last element are zero**: `451` to `465`. -/
theorem sum_zero (L : Lib c S) (hp : Placed code k) (he : OEntry c) (H : At451 k c lines inP hs hd ho tn gs suP σc st) : Eventually (step1 Host.exe) (At465 k c lines inP hs hd ho tn gs suP σc) st := by
  obtain ⟨-, hn5, hn56⟩ := he.n_ge
  have hR := H.s.in_.at_
  have g := hR.got he (f := "memset") (by decide)
  refine hR.go hp he [(gotAddr "memset", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 465)).toBitVec (known := []) (walkOk.ex okSb) ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial
    ⟨got_al "memset" (r := 1) (by decide) rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_cmp, ev_bin, ev_reg, env_reg, H.rax, and_self_ap, ev_lit]
    intro h
    exact H.ne (by simpa [CmpOp.apply, low] using h)
  · dsimp only
    rw [ev_cmp, ev_reg, env_reg, H.rbx, ev_lit, cmp_ult_small (by omega) (by decide), decide_eq_false (by omega)]
    exact Bool.false_ne_true
  have H1 := W1.call he hR (ours0 rfl) (l := "memset") (j := 465) rfl rfl
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 (24 * c.n - 24) := by
    refine (W1.regs (.rdx, .bin .add .W64 (.reg .r14) (.lit 18446744073709551592)) (by simp [toSb])).trans ?_
    show BinOp.apply .add .W64 (reg st.data .r14) (BitVec.ofNat 64 18446744073709551592) = _
    rw [H.r14, add_small]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine H1.memset L he (b := (suP, 24 * c.n)) (n := 24 * c.n - 24) (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))) ((W1.regs (.rdi, .reg .rax) (by simp [toSb])).trans H.rax) (by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega)
    (Nat.sub_le _ _) fun st2 H2 K2 hz ↦ .done _ ⟨?_, (K2.regs .rbx rfl).trans ((W1.regs (.rbx, .reg .rax) (by simp [toSb])).trans H.rax), (K2.regs .r14 rfl).trans ((W1.regs (.r14, .reg .r14) (by simp [toSb])).trans H.r14),
      K2.fw ((W1.fws [(56, .reg .rax, suP), (144, .reg .rbx, BitVec.ofNat 64 c.n), (152, .reg .rbx, BitVec.ofNat 64 c.n)] (by simp [toSb]) ⟨H.rax, H.rbx, H.rbx, trivial⟩).append (W1.fwKeep H.lim)), fun i hi ↦ ?_⟩
  · refine H.s.keep he (bl' := [(suP, 24 * c.n)]) (W1.andThen rfl (rs := [.r13, .rbp, .r15]) (by simp [toSb]) (K2.ke [.r13, .rbp, .r15])) (fun _ h ↦ h) H2 fun b hb q hq ↦ ⟨id, fun hq' ↦ ?_⟩
    have hR' : ORun c lines ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) c.sp1 c.pf c.h.proof σc st.data := hR.run
    exact hR'.head_off he hb hq (Nat.lt_of_lt_of_le hq' (Nat.sub_le _ _))
  · have := hz i (by rw [List.length_replicate]; exact hi)
    rw [this, List.getElem_replicate, W1.regs (.rsi, .lit 0) (by simp [toSb])]
    rfl

/-- **The last element and the job's words**: `465` to the division, of `32` bits where the steps' number has no more. -/
theorem sum_words (hp : Placed code k) (he : OEntry c) (H : At465 k c lines inP hs hd ho tn gs suP σc st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtDiv k c lines inP hs hd ho tn gs suP 543 σc st' ∨ (AtDiv k c lines inP hs hd ho tn gs suP 548 σc st' ∧ c.n < 2 ^ 32)) st := by
  obtain ⟨-, hn5, hn56⟩ := he.n_ge
  have hR : AtL k c lines ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) c.sp1 c.pf c.h.proof σc 465 st := H.s.in_.at_
  have hpB : (suP, 24 * c.n) ∈ (suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken) := List.mem_cons_self ..
  have hrS : Reg1 c.dc st.data (suP + BitVec.ofNat 64 (24 * c.n - 24), 24) := (hR.run.block_reg he hpB).sub (by decide) (by show 24 * c.n - 24 + 24 ≤ 24 * c.n; omega)
  have hnw : suP.toNat + 24 * c.n ≤ 2 ^ 64 := (hR.run.block_reg he hpB).2.2.1
  have hOurs : ∀ (T : To), T.hp = [(1, [(0, 24)])] → ∀ q, T.Heap (VEnv st.data c.dc [(suP + BitVec.ofNat 64 (24 * c.n - 24), 24)] [] (vals [BitVec.ofNat 64 c.n, BitVec.ofNat 64 c.n, c.colP, BitVec.ofNat 64 c.col.size, suP, BitVec.ofNat 64 c.n])) q → InRange suP (24 * c.n) q :=
    fun T hT q hq ↦ inRange_sub (heap1 hT (b := suP + BitVec.ofNat 64 (24 * c.n - 24)) (n := 24) rfl hq) (by omega)
  have hch : chS.eval (VEnv st.data c.dc [(suP + BitVec.ofNat 64 (24 * c.n - 24), 24)] [] (vals [BitVec.ofNat 64 c.n, BitVec.ofNat 64 c.n, c.colP, BitVec.ofNat 64 c.col.size, suP, BitVec.ofNat 64 c.n])) = BitVec.ofNat 64 512 := by
    show (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 c.n) (BitVec.ofNat 64 512) then BitVec.ofNat 64 c.n else BitVec.ofNat 64 512) = _
    rw [cmp_ult_small (by omega) (by decide), decide_eq_false (by omega)]
    rfl
  have fin : ∀ (j : Nat) (b : Bool) st1, AtL k c lines ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) c.sp1 c.pf c.h.proof σc j st1 →
      Went k c lines ((suP, 24 * c.n) :: (sumBl c inP hs hd ho tn gs ++ inB inP :: c.mv.taken)) c.sp1 c.pf c.h.proof σc (VEnv st.data c.dc [(suP + BitVec.ofNat 64 (24 * c.n - 24), 24)] [] (vals [BitVec.ofNat 64 c.n, BitVec.ofNat 64 c.n, c.colP, BitVec.ofNat 64 c.col.size, suP, BitVec.ofNat 64 c.n])) (toSc j b) st st1 →
      AtDiv k c lines inP hs hd ho tn gs suP j σc st1 ∧ b = decide (c.n / 2 ^ 32 = 0) := fun j b st1 H1 W ↦ by
    refine ⟨⟨?_, W.regs (.rax, .var 5) (by simp [toSc]), W.regs (.rdx, .lit 0) (by simp [toSc]), (W.regs (.rcx, chS) (by simp [toSc])).trans hch, W.regs (.rbx, .var 0) (by simp [toSc]), ?_, fun i hi ↦ ?_⟩, ?_⟩
    · exact H.s.keep he (bl' := [(suP, 24 * c.n)]) (W.ke (rs := [.r13, .rbp, .r15]) rfl (by simp [toSc])) (fun _ h ↦ h) H1 fun b hb q hq ↦ ⟨id, fun hq' ↦ hR.run.head_off he hb hq (hOurs _ rfl q hq')⟩
    · exact ((W.fwKeep (H.ws.sub (ws' := [(56, suP), (144, BitVec.ofNat 64 c.n)]) (by simp))).append (W.fws [(272, .ptr 0 104, c.l + BitVec.ofNat 64 104), (280, .ptr 0 512, c.l + BitVec.ofNat 64 512), (288, .var 2, c.colP), (296, .var 3, BitVec.ofNat 64 c.col.size),
        (304, .ptr 0 592, c.l + BitVec.ofNat 64 592), (696, .ptr 0 272, c.l + BitVec.ofNat 64 272), (192, .var 4, suP), (200, chS, BitVec.ofNat 64 512), (208, .var 5, BitVec.ofNat 64 c.n)] (by simp [toSc]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hch, rfl, trivial⟩)).append (W.fwKeep (H.ws.sub (ws' := [limW]) (by simp)))
    · rcases Nat.lt_or_ge i (24 * c.n - 24) with h | h
      · exact (W.off he hR.run hpB (Sub.refl _) rfl (r := 1) (o := 24 * c.n - 24) (m := 24) rfl (by show 24 * c.n - 24 + 24 ≤ 24 * c.n; omega) (by show i < 24 * c.n; exact hi) (.inl h)).trans (H.zero i h)
      · obtain ⟨t, rfl⟩ : ∃ t, i = 24 * c.n - 24 + t := ⟨i - (24 * c.n - 24), by omega⟩
        have hz : ∀ o, o = 0 ∨ o = 8 ∨ o = 16 → ∀ u < 8, st1.data.dmem.get? (suP + BitVec.ofNat 64 (24 * c.n - 24 + (o + u))) = some 0 := fun o ho' u hu ↦ by
          have hw := W.words (1, o, .lit 0) (by rcases ho' with rfl | rfl | rfl <;> simp [toSc])
          have := (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hw) u hu
          rw [← this, ← Prove.add_add_ofNat, ← Prove.add_add_ofNat]
          rfl
        rcases (by omega : t < 8 ∨ 8 ≤ t ∧ t < 16 ∨ 16 ≤ t ∧ t < 24) with h | h | h
        · simpa using hz 0 (by simp) t h
        · have := hz 8 (by simp) (t - 8) (by omega); rwa [show 8 + (t - 8) = t by omega] at this
        · have := hz 16 (by simp) (t - 16) (by omega); rwa [show 16 + (t - 16) = t by omega] at this
    · have h := W.conds _ (List.mem_singleton_self _)
      have h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 c.n) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = b := h
      rw [ProverX64V3Clmul.Trace.shr_apply (by omega) 32 (by decide), cmp_eq_small (by omega) (by decide)] at h
      exact h.symm
  refine hR.goW hp he [(suP + BitVec.ofNat 64 (24 * c.n - 24), 24)] (vals [BitVec.ofNat 64 c.n, BitVec.ofNat 64 c.n, c.colP, BitVec.ofNat 64 c.col.size, suP, BitVec.ofNat 64 c.n]) (known := []) (walkOk.ex okSc) ⟨rfl, trivial⟩ rfl ⟨hrS, trivial⟩ (ap_one _ _) trivial
    ⟨H.ws.get 2 rfl, H.s.in_.ws.get 8 rfl, H.s.in_.ws.get 6 rfl, H.s.in_.ws.get 1 rfl, H.ws.get 0 rfl, H.ws.get 1 rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩ ⟨(fun q hq ↦ .inr ⟨_, hpB, hOurs _ rfl q hq⟩), (fun q hq ↦ .inr ⟨_, hpB, hOurs _ rfl q hq⟩), trivial⟩
    ⟨fun st1 H1 W ↦ .done _ (.inl (fin 543 false st1 H1 W).1), fun st1 H1 W ↦ .done _ (.inr ⟨(fin 548 true st1 H1 W).1, ?_⟩), trivial⟩
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (BinOp.apply .add .W64 (reg st.data .rbx) (reg st.data .r14)) = suP + BitVec.ofNat 64 (24 * c.n - 24) + BitVec.ofInt 64 0
    rw [H.rbx, H.r14, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    have e : BitVec.ofNat 64 (24 * c.n) = BitVec.ofNat 64 (24 * c.n - 24) + BitVec.ofNat 64 24 := by rw [← BitVec.ofNat_add]; congr 1; omega
    rw [e]
    exact neg24 _ _
  · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 c.n) (BitVec.ofNat 64 c.n)) (BitVec.ofNat 64 0) ≠ true
    rw [and_self_ap, cmp_eq_small (by omega) (by decide), decide_eq_false (by omega)]
    exact Bool.false_ne_true
  · have := (fin 548 true st1 H1 W).2
    have := of_decide_eq_true this.symm
    omega

/-- **The chunks are counted**, from either division to the dispatch's head. -/
theorem sum_count (hp : Placed code k) (he : OEntry c) (H : AtDiv k c lines inP hs hd ho tn gs suP 543 σc st ∨ (AtDiv k c lines inP hs hd ho tn gs suP 548 σc st ∧ c.n < 2 ^ 32)) :
    Eventually (step1 Host.exe) (At559 k c lines inP hs hd ho tn gs suP σc) st := by
  obtain ⟨⟨m, hm⟩, hn5, hn56⟩ := he.n_ge
  have hq : c.n / 512 < 2 ^ 56 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn56
  have hn0 : c.n % 512 = 0 := by omega
  -- From the quotient `q` on.
  have fin : ∀ (i : Nat) (q : Sym) st0 st1, AtDiv k c lines inP hs hd ho tn gs suP i σc st0 → walkOk [559] (i + 1) (withB [] (withV [] (vS [] [] ((.rsp, .ptr 0 16) :: []) []))) [] [toSd q] = true →
      AtL k c lines (([(suP, 24 * c.n)] ++ sumBl c inP hs hd ho tn gs) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc (i + 1) st1 → (∀ q, st1.data.dmem.get? q = st0.data.dmem.get? q) → reg st1.data .rdx = 0 →
      q.eval (VEnv st1.data c.dc [] [] (fun _ ↦ 0)) = BitVec.ofNat 64 (c.n / 512) → (∀ r', r' ≠ .rax → r' ≠ .rdx → reg st1.data r' = reg st0.data r') → Eventually (step1 Host.exe) (At559 k c lines inP hs hd ho tn gs suP σc) st1 := fun i q st0 st1 D hw H1 hm hdx hqv hr ↦ by
    refine H1.goW hp he [] (fun _ ↦ 0) (known := []) (walkOk.ex hw) trivial rfl trivial (ap_ro (by simp)) trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun st2 H2 W ↦ .done _ ⟨?_, ?_, ?_, ?_, fun i hi ↦ ?_⟩, trivial⟩
    · have L0 := D.s.in_.at_.run.lst he D.s.in_.at_.rsp D.s.in_.at_.df
      have S1 : SumS k c lines inP hs hd ho tn gs [(suP, 24 * c.n)] (i + 1) σc st1 := by
        have f : ∀ {ws}, FWs c st0.data.dmem ws → FWs c st1.data.dmem ws := fun h p hp' ↦ (h p hp').of_agree fun _ _ ↦ hm _
        have hbs : ∀ bl, BlSame bl st0.data.dmem st1.data.dmem := fun _ _ _ q _ ↦ hm q
        exact ⟨⟨H1, f D.s.in_.ws, D.s.in_.ins.same (m := 98304) (hbs [inB inP]) (List.mem_singleton_self _) (by decide), D.s.in_.al, D.s.in_.held.trans (hbs _)⟩, f D.s.ws, (hr _ (by decide) (by decide)).trans D.s.r13, (hr _ (by decide) (by decide)).trans D.s.rbp,
          (hr _ (by decide) (by decide)).trans D.s.r15, D.s.dat.agree (hbs _)⟩
      exact S1.keep he (bl' := [(suP, 24 * c.n)]) (W.ke (rs := [.r13, .rbp, .r15]) rfl (by simp [toSd])) (fun _ h ↦ h) H2 fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
    · exact (W.regs (.rbx, .reg .rbx) (by simp [toSd])).trans ((hr _ (by decide) (by decide)).trans D.rbx)
    · refine (W.regs (.r14, cnS q) (by simp [toSd])).trans ?_
      show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (q.eval _) (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.apply .ult .W64 (reg st1.data .rdx) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
      rw [hqv, hdx, show CmpOp.apply .ult .W64 0 (BitVec.ofNat 64 1) = true by decide, ite_eq_left rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact sub_all _
    · refine (W.fws [(344, .ptr 0 696, c.l + BitVec.ofNat 64 696), (352, .ptr 0 192, c.l + BitVec.ofNat 64 192), (416, .ptr 0 344, c.l + BitVec.ofNat 64 344)] (by simp [toSd]) ⟨rfl, rfl, rfl, trivial⟩).append (W.fwKeep fun p hp' ↦ (D.ws p hp').of_agree fun _ _ ↦ hm _)
    · exact ((W.blocks he H1.run (bl' := [(suP, 24 * c.n)]) (fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) fun _ _ _ _ ↦ heap0 rfl) _ (List.mem_singleton_self _) _ (inRange_of_lt _ hi)).trans ((hm _).trans (D.zero i hi))
  rcases H with H | ⟨H, h32⟩
  · refine H.s.in_.at_.div hp he (.inr rfl) (r := .rcx) div543 (by rw [H.rdx]; rfl) (by rw [H.rcx]; decide) fun st1 H1 hm hax hdx hr _ ↦ fin 543 (.reg .rax) st st1 H okSd H1 hm ?_ ?_ hr
    · rw [hdx, H.rax, H.rcx]
      simp only [umodW, low_W64, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show c.n < 2 ^ 64 by omega), show 512 % 2 ^ Width.W64.bits = 512 by decide, hn0]
      rfl
    · refine hax.trans ?_
      rw [H.rax, H.rcx]
      simp only [udivW, low_W64, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show c.n < 2 ^ 64 by omega), show 512 % 2 ^ Width.W64.bits = 512 by decide]
  · refine H.s.in_.at_.div hp he (.inl rfl) (r := .rcx) div548 (by rw [H.rdx]; rfl) (by rw [H.rcx]; decide) fun st1 H1 hm hax hdx hr _ ↦ fin 548 (.un .trunc .W32 (.reg .rax)) st st1 H okSd2 H1 hm ?_ ?_ hr
    · rw [hdx, H.rax, H.rcx]
      unfold umodW
      rw [low32 h32, low32 (by decide), hn0]
      rfl
    · show UnOp.apply .trunc .W32 (reg st1.data .rax) = _
      rw [hax, H.rax, H.rcx]
      unfold udivW
      rw [low32 h32, low32 (by decide)]
      exact trunc32 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h32)

/-- **From the folds to the step sums' dispatch.** -/
theorem sums_head (L : Lib c S) (hp : Placed code k) (he : OEntry c) (H : At431 k c lines inP hs hd ho tn gs σc st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ suP σ, At559 k c lines inP hs hd ho tn gs suP σ st') st :=
  bindR (sum_alloc L hp he H) fun _ ⟨suP, σ, H1⟩ _ ↦ (((sum_zero L hp he H1).bind fun _ H2 ↦ sum_words hp he H2).bind fun _ H3 ↦ sum_count hp he H3).mono fun _ h ↦ .inl ⟨suP, σ, h⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.sums_head
