module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SumsJob
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.EndWalks
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.SumsHead
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverX64V3Clmul.KeccakGkr.Prove.Copy
import ProverAsm.Heavy

/-!
# `open`: the frees after the step sums (x86-64)

The code writes the sums' vector in the frame and frees each group's `BitFold` (two blocks), then the outputs' buffer, the slots' and the groups'.

- `FrS`: what the frees keep; `free_hdr`: a vector is freed, if it has a block;
- `fr_start` (`692` to `709` or `720`), `fr_loop` (the groups' folds), `fr_end` (`720` to `737`); `sums_cut`: from `692` to the cut of directive `737`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement (F192At)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt FoldAt)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The frame's words that the frees need or keep. -/
def frWs [Kraken.Labels] (c : OCall) (suP : BitVec 64) (hs hd ho : VecHdr) : List (Nat × BitVec 64) :=
  [(32, hs.cap), (80, hs.ptr), (104, hd.cap), (112, hd.ptr), (512, ho.cap), (728, BitVec.ofNat 64 c.n), (736, suP), (744, BitVec.ofNat 64 c.n), limW, (64, c.X.it)]

/-- **The frees**, at directive `j`: the blocks `l` are left besides the inputs' and the moved ones, the sums' among them. -/
structure FrS [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP suP : BitVec 64) (hs hd ho : VecHdr) (l : List Region) (j : Nat) (σc : RtState) (st : MachineState) : Prop where
  in_ : InAt k c lines ((suP, 24 * c.n) :: l) inP σc j st
  ws : FWs c st.data.dmem (frWs c suP hs hd ho)
  r13 : reg st.data .r13 = c.ea
  rbp : reg st.data .rbp = c.ia
  sums : EsF st.data.dmem suP c.n fun i ↦ c.inSums.getD i 0

/-- The two blocks of a group's `BitFold`. -/
def foldB (c : OCall) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (t : Nat) : List Region :=
  [(foldY c inP hs hd ho gs).tB t (tn t).1, (foldY c inP hs hd ho gs).nB t (tn t).2]

/-- The blocks of `m` groups from `t` on. -/
def foldBs (c : OCall) (inP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (t m : Nat) : List Region := (List.range' t m).flatMap (foldB c inP hs hd ho tn gs)

/-- **The folds' loop** at directive `709`: group `t` is next, `m + 1` are left. The outputs' buffer has the folds' capacities, none zero, and blocks. -/
structure At709 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP suP : BitVec 64) (hs hd ho : VecHdr) (tn : Nat → BitVec 64 × BitVec 64) (gs : List (List Nat)) (t m : Nat) (σc : RtState) (st : MachineState) : Prop where
  s : FrS k c lines inP suP hs hd ho (foldBs c inP hs hd ho tn gs t (m + 1) ++ foldBlk hs hd ho) 709 σc st
  len : t + (m + 1) = gs.length
  cap : ho.cap.toNat = gs.length
  rbx : reg st.data .rbx = ho.ptr
  r12 : reg st.data .r12 = (Kraken.label! "free").toBitVec
  r14 : reg st.data .r14 = BitVec.ofNat 64 (m + 1)
  r15 : reg st.data .r15 = ho.ptr + BitVec.ofNat 64 (56 * t + 32)
  out : ∀ u < gs.length, ∃ a b : Nat, a ≠ 0 ∧ b ≠ 0 ∧ a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ WordAt st.data.dmem (ho.ptr + BitVec.ofNat 64 (56 * u)) 8 a ∧ WordAt st.data.dmem (ho.ptr + BitVec.ofNat 64 (56 * u + 8)) 8 (tn u).1.toNat ∧
    WordAt st.data.dmem (ho.ptr + BitVec.ofNat 64 (56 * u + 24)) 8 b ∧ WordAt st.data.dmem (ho.ptr + BitVec.ofNat 64 (56 * u + 32)) 8 (tn u).2.toNat

/-- **The folds are freed** (directive `720`). -/
structure At720 [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP suP : BitVec 64) (hs hd ho : VecHdr) (σc : RtState) (st : MachineState) : Prop where
  s : FrS k c lines inP suP hs hd ho (foldBlk hs hd ho) 720 σc st
  rbx : reg st.data .rbx = ho.ptr

/-! ## The walks -/

def isZ (i : Nat) (b : Bool) : SBool × Bool := (.cmp .eq .W64 (.var i) (.lit 0), b)
def isZA (i : Nat) (b : Bool) : SBool × Bool := (.cmp .eq .W64 (.bin .and .W64 (.var i) (.var i)) (.lit 0), b)

def toF (j : Nat) (b : Bool) (rs : List (Reg64 × Sym)) : To where
  stop := .at j
  regs := same [.r13, .rbp] ++ [(.rbx, .var 2)] ++ rs
  words := [(0, 728, .reg .rbx), (0, 736, .var 0), (0, 744, .var 1)]
  fr := [(728, 752)]
  conds := [isZA 3 b]
def saF : SState := libS "free" [fwV 56 0, fwV 144 1, fwV 520 2, fwV 528 3]
/-- To a fold's `free`: the block's address is the variable `1`. -/
def toFr (n : Nat) : To := toFree n (same [.rbx, .rbp, .r13, .r14] ++ [(.r12, .label "free"), (.r15, .ptr 1 32)])
def sF (o : Nat) : SState := vS [56] [1] [(.rsp, .ptr 0 16), (.r12, .label "free"), (.r15, .ptr 1 32)] [⟨1, o, 8, .var 0⟩, ⟨1, o + 8, 8, .var 1⟩]
def toNx (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same [.rbx, .rbp, .r12, .r13] ++ [(.r14, .bin .sub .W64 (.reg .r14) (.lit 1)), (.r15, .bin .add .W64 (.lit 56) (.reg .r15))]
  conds := [(.cmp .eq .W64 (.bin .sub .W64 (.reg .r14) (.lit 1)) (.lit 0), b)]

/-- The state before the three headers: the vectors' words, the variables of the steps, the claim's address. -/
def hdS : SState := vS [8, 8] [1, 2] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "free"⟩, ⟨2, 0, 8, .var 4⟩, fwV 512 0, fwV 32 1, fwV 80 2, fwV 368 3, fwV 104 5, fwV 112 6] [] [(.label "free@GOTPCREL", 1, 0), (.ptr 0 896, 2, 0)]
/-- A vector's `free`, if its capacity, the variable `z`, is not zero. -/
def toH1 (n : Nat) (R : List (Reg64 × Sym)) (z : Nat) (v : Sym) : To := { stop := .call "free" n, rsp := 8, regs := (.rdi, v) :: R, conds := [isZ z false] }
def toH2 (n : Nat) (R : List (Reg64 × Sym)) (z : Nat) : To := { stop := .at n, regs := R, conds := [isZ z true] }
def rsH2 : List (Reg64 × Sym) := [(.r13, .reg .r13), (.rbp, .reg .rbp), (.rbx, .var 4), (.r14, .var 3)]
def rsH3 : List (Reg64 × Sym) := [(.r13, .reg .r13), (.rbp, .reg .rbp), (.rbx, .reg .rbx), (.r14, .reg .r14)]

theorem okF0 : walkOk [709, 720] 692 saF [] [toF 709 false [(.r12, .label "free"), (.r14, .var 3), (.r15, .bin .add .W64 (.var 2) (.lit 32))], toF 720 true []] = true := by decide +kernel
theorem okF1 : walkOk [714] 709 (sF 0) zero0 [toFr 714] = true := by decide +kernel
theorem okF2 : walkOk [709, 720] 714 (sF 24) zero0 [toFr 719] = true := by decide +kernel
theorem okF3 : walkOk [709, 720] 719 (vS [] [] [(.rsp, .ptr 0 16)] []) [] [toNx 709 false, toNx 720 true] = true := by decide +kernel
theorem okH1 : walkOk [725] 720 hdS [] [toH1 725 (same [.r13, .rbp]) 0 (.reg .rbx), toH2 725 (same [.r13, .rbp]) 0] = true := by decide +kernel
theorem okH2 : walkOk [732] 725 hdS [] [toH1 732 rsH2 1 (.var 2), toH2 732 rsH2 1] = true := by decide +kernel
theorem okH3 : walkOk [737] 732 hdS [] [toH1 737 rsH3 5 (.var 6), toH2 737 rsH3 5] = true := by decide +kernel

end

public section

theorem eq_zero_iff (x : BitVec 64) (b : Bool) (h : CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0) = b) : b = decide (x = 0) := by
  rw [← h]
  show (low .W64 x == low .W64 (BitVec.ofNat 64 0)) = _
  rw [low_W64, low_W64]
  rfl

section
variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {d : MachineData}

/-- The run's blocks in another order. -/
theorem ORun.reorder {bl bl' : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} (h : ORun c lines bl sp' pf' pv σc d) (hp : bl.Perm bl') : ORun c lines bl' sp' pf' pv σc d :=
  { h with
    blocks := fun b hb ↦ h.blocks b (hp.mem_iff.mpr hb)
    blApart := (hp.pairwise_iff fun h ↦ Or.symm h).mp h.blApart
    blOff := fun b hb ↦ h.blOff b (hp.mem_iff.mpr hb) }

omit [Kraken.Labels] in
/-- An array's elements as the cuts state them. -/
theorem esAt_arr {d : DataMem} {p : BitVec 64} {n : Nat} {xs : Array E} (hn : xs.size = n) (hw : NoWrap p (24 * n)) (h : EsF d p n fun i ↦ xs.getD i 0) : ProverAsm.Statement.Bus.EsAt d p xs.toList :=
  esAt_of (by rw [Array.length_toList, hn]) hw fun i hi ↦ by
    show EAt d _ (xs.toList.getD i 0)
    rw [show xs.toList.getD i 0 = xs.getD i 0 by simp [List.getD_eq_getElem?_getD]]
    exact h i hi

theorem of_nw (he : OEntry c) : NoWrap (c.of 736) 24 := by
  have hfr := he.frameOk.1
  have hl : c.dc.base = c.l := rfl
  have hba := hfr.base_add (o := 752) (show 752 < 840 by decide)
  have htop := hfr.top
  rw [hl] at hba htop
  have e74 : openK.fsz = 840 := rfl
  rw [of_eq]
  show (c.l + BitVec.ofNat 64 752).toNat + 24 ≤ 2 ^ 64
  omega

/-- A block in the middle is off the others. -/
theorem ORun.mid_off {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} (he : OEntry c) {l1 l2 : List Region} {b b' : Region} (h : ORun c lines (l1 ++ b :: l2) sp' pf' pv σc d) (hb : b' ∈ l1 ++ l2) {q : BitVec 64} (hq : InRange b'.1 b'.2 q) : ¬InRange b.1 b.2 q := by
  have hp := List.pairwise_append.mp h.blApart
  have n1 := (h.block_reg he (b := b) (by simp)).2.2.1
  have n2 := (h.block_reg he (b := b') (by rcases List.mem_append.mp hb with h | h <;> simp [h])).2.2.1
  rcases List.mem_append.mp hb with hb | hb
  · exact fun hq' ↦ ProverX64V3Clmul.Runtime.not_inRange_of_apart (hp.2.2 b' hb b (List.mem_cons_self ..)) n2 n1 hq' hq
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp hp.2.1).1 b' hb) n1 n2 hq

end

section
variable [Host] {k S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {st : MachineState} {inP suP : BitVec 64} {hs hd ho : VecHdr} {gs : List (List Nat)} {tn : Nat → BitVec 64 × BitVec 64}

/-- **Across a stretch** that leaves the sums, the inputs and the moved blocks alone. -/
theorem FrS.keep (he : OEntry c) {l l' : List Region} {i j : Nat} (h : FrS k c lines inP suP hs hd ho l i σc st) {σ' : RtState} {st' : MachineState} {rs : List Reg64} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop} (K : Ke c rs dr G D σc σ' st st') (hr : ∀ r ∈ [Reg64.r13, .rbp], r ∈ rs)
    (H : AtL k c lines (((suP, 24 * c.n) :: l') ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σ' j st') (hD : ∀ b ∈ (suP, 24 * c.n) :: inB inP :: c.mv.taken, ∀ q, InRange b.1 b.2 q → ¬G q ∧ ¬D q)
    (ho1 : (((inWs c inP).map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && dr.all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl)
    (ho2 : (((frWs c suP hs hd ho).map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && dr.all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl) : FrS k c lines inP suP hs hd ho l' j σ' st' where
  in_ := h.in_.keep he K H (fun b hb ↦ hD b (List.mem_cons_of_mem _ hb)) ho1
  ws := K.fw h.ws ho2
  r13 := (K.regs .r13 (hr _ (by simp))).trans h.r13
  rbp := (K.regs .rbp (hr _ (by simp))).trans h.rbp
  sums := h.sums.same (K.blk he h.in_.at_.run (bl' := [(suP, 24 * c.n)]) (fun b hb ↦ by rw [List.mem_singleton.mp hb]; simp) fun b hb q hq ↦ hD b (List.mem_singleton.mp hb ▸ List.mem_cons_self ..) q hq) (List.mem_singleton_self _) (Nat.le_refl _)

/-- **A call of `free`** on one of the blocks. -/
theorem FrS.free (L : Lib c S) (he : OEntry c) {l1 l2 : List Region} {b : Region} {i n : Nat} {st0 st1 : MachineState} (h : FrS k c lines inP suP hs hd ho (l1 ++ b :: l2) i σc st0) {rs : List Reg64} (hr : ∀ r ∈ [Reg64.r13, .rbp], r ∈ rs) (hrs : rs.all calleeSaved = true)
    {env : Env} {T : To} (W : Went k c lines (((suP, 24 * c.n) :: (l1 ++ b :: l2)) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc env T st0 st1) (t1 : T.hp = []) (t2 : T.fr = []) (t3 : ∀ r ∈ rs, (r, Sym.reg r) ∈ T.regs) (t4 : ∀ r, env.regs r = NativeRustcX64.reg st0.data r)
    (hre : Reaches st0 st1) (H1 : AtCall k c lines (((suP, 24 * c.n) :: (l1 ++ b :: l2)) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc "free" n st1) (B1 : BlSame (l1 ++ b :: l2) st0.data.dmem st1.data.dmem) (hdi : reg st1.data .rdi = b.1) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', FrS k c lines inP suP hs hd ho (l1 ++ l2) n σ' st' ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) ∧ BlSame (l1 ++ l2) st0.data.dmem st'.data.dmem) st1 := by
  have e : ((suP, 24 * c.n) :: (l1 ++ b :: l2)) ++ inB inP :: c.mv.taken = ((suP, 24 * c.n) :: l1) ++ b :: (l2 ++ inB inP :: c.mv.taken) := by simp
  have H1' := H1
  rw [e] at H1'
  have hR0 := h.in_.at_.run
  rw [e] at hR0
  refine H1'.freeMid L he hre hdi fun st2 σ2 H2 K2 B2 ↦ .done _ ⟨σ2, ?_, fun r hr ↦ K2.regs r hr, (B1.sub fun x h ↦ ?_).trans (B2.sub fun x h ↦ ?_)⟩
  · have KK : Ke c rs [(0, 16)] (InRange b.1 b.2) (fun _ ↦ False) σc σ2 st0 st2 := by
      exact (W.andThen t1 t3 (K2.ke rs hrs) t4).cover (by simp) fun ab h ↦ ⟨(0, 16), by simp, by
        obtain rfl : ab = (0, 16) := by simpa [t2] using h
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
    refine h.keep he KK hr (by simpa using H2) fun b' hb' q hq ↦ ⟨hR0.mid_off he ?_ hq, id⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · simp
    · exact List.mem_append_right _ (List.mem_append_right _ hb')
  · rcases List.mem_append.mp h with h | h <;> simp [h]
  · rcases List.mem_append.mp h with h | h <;> simp [h]

/-- **One block of a fold is freed.** -/
theorem fr_one (hp : Placed code k) (L : Lib c S) (he : OEntry c) {i n o : Nat} {cuts : List Nat} (hw : walkOk cuts i (sF o) zero0 [toFr n] = true) {l2 : List Region} {b : Region} (H : FrS k c lines inP suP hs hd ho (b :: l2) i σc st) {q : BitVec 64} (hreg : Reg1 c.dc st.data (q, 56))
    (r12 : reg st.data .r12 = (Kraken.label! "free").toBitVec) (r15 : reg st.data .r15 = q + BitVec.ofNat 64 32) {a : Nat} (a0 : a ≠ 0) (a1 : a < 2 ^ 64) (w1 : WordAt st.data.dmem (q + BitVec.ofNat 64 o) 8 a) (w2 : WordAt st.data.dmem (q + BitVec.ofNat 64 (o + 8)) 8 b.1.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', FrS k c lines inP suP hs hd ho l2 n σ' st' ∧ (∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], reg st'.data r = reg st.data r) ∧ BlSame l2 st.data.dmem st'.data.dmem) st := by
  have hR := H.in_.at_
  have ha : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a1]
  refine hR.go hp he [(q, 56)] [1] (vals [BitVec.ofNat 64 a, b.1]) (Host.addrOf (k + n)).toBitVec (known := [(.r12, .label "free"), (.r15, .ptr 1 32)]) (walkOk.ex hw) ⟨rfl, trivial⟩ ⟨hreg, trivial⟩ (ap_ro (by simp)) ⟨r12, r15.trans rfl, trivial⟩
    ⟨show WordAt _ (q + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 a).toNat by rw [ha]; exact w1, w2, trivial⟩ trivial trivial ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_cmp, ev_var, env_var, ev_lit]
    intro h
    have h0 : BitVec.ofNat 64 a = 0 := by simpa [CmpOp.apply, low, vals] using h
    rw [h0] at ha
    exact a0 ha.symm
  · have H1 := W1.call he hR (ours0 rfl) (l := "free") (j := n) rfl rfl
    have hsame : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], (r, Sym.reg r) ∈ (toFr n).regs := fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hr))
    refine (FrS.free L he (l1 := []) H (rs := [.rbx, .rbp, .r13, .r14]) (by simp) (by decide) W1 rfl rfl hsame (fun r ↦ rfl) W1.reach H1 (W1.blocks he hR.run (fun b' h ↦ ?_) fun _ _ _ _ ↦ heap0 rfl) (W1.reg (v := .var 1) (by simp [toFr, toFree]) rfl)).mono
      fun st2 ⟨σ2, h1, h2, h3⟩ ↦ ⟨σ2, h1, fun r hr ↦ ?_, h3⟩
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (h2 _ rfl).trans (W1.regs _ (hsame _ (by simp)))
      · exact (h2 _ rfl).trans ((W1.regs (.r12, .label "free") (by simp [toFr, toFree])).trans r12.symm)
      · exact (h2 _ rfl).trans (W1.regs _ (hsame _ (by simp)))
      · exact (h2 _ rfl).trans ((W1.regs (.r15, .ptr 1 32) (by simp [toFr, toFree])).trans (r15.trans rfl).symm)

/-- **One group's folds are freed**; `ih`: the other groups'. -/
theorem fr_step (hp : Placed code k) (L : Lib c S) (he : OEntry c) {m t : Nat} (H : At709 k c lines inP suP hs hd ho tn gs t m σc st)
    (ih : ∀ m', m = m' + 1 → ∀ (σ1 : RtState) (st1 : MachineState), At709 k c lines inP suP hs hd ho tn gs (t + 1) m' σ1 st1 → Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', At720 k c lines inP suP hs hd ho σ' st') st1) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', At720 k c lines inP suP hs hd ho σ' st') st := by
  have hl := H.len
  have hcap : ho.cap ≠ 0 := fun e ↦ by have := H.cap; rw [e] at this; change 0 = _ at this; omega
  have hoB : ho.block 56 = [(ho.ptr, 56 * gs.length)] := by rw [block_of hcap, H.cap]
  have hmem : ∀ l : List Region, (ho.ptr, 56 * gs.length) ∈ l ++ foldBlk hs hd ho := fun l ↦ List.mem_append_right _ (List.mem_append_left _ (by rw [hoB]; exact List.mem_singleton_self _))
  have eB : foldBs c inP hs hd ho tn gs t (m + 1) ++ foldBlk hs hd ho = (foldY c inP hs hd ho gs).tB t (tn t).1 :: ((foldY c inP hs hd ho gs).nB t (tn t).2 :: (foldBs c inP hs hd ho tn gs (t + 1) m ++ foldBlk hs hd ho)) := by
    simp [foldBs, List.range'_succ, foldB]
  have F0 := H.s
  rw [eB] at F0
  have rg0 : ∀ {l : List Region} {j : Nat} {σ1 : RtState} {s1 : MachineState}, FrS k c lines inP suP hs hd ho l j σ1 s1 → (ho.ptr, 56 * gs.length) ∈ l → Reg1 c.dc s1.data (ho.ptr + BitVec.ofNat 64 (56 * t), 56) := fun h hb ↦
    (h.in_.at_.run.block_reg he (b := (ho.ptr, 56 * gs.length)) (List.mem_append_left _ (List.mem_cons_of_mem _ hb))).sub (by decide) (by show 56 * t + 56 ≤ 56 * gs.length; omega)
  have hm1 : (ho.ptr, 56 * gs.length) ∈ (foldY c inP hs hd ho gs).nB t (tn t).2 :: (foldBs c inP hs hd ho tn gs (t + 1) m ++ foldBlk hs hd ho) := List.mem_cons_of_mem _ (hmem _)
  obtain ⟨a, b, a0, b0, a1, b1, w1, w2, w3, w4⟩ := H.out t (by omega)
  refine (fr_one hp L he okF1 F0 (rg0 F0 (List.mem_cons_of_mem _ hm1)) H.r12 (by rw [H.r15, Prove.add_add_ofNat]) a0 a1 (by rw [Prove.add_add_ofNat]; exact w1) (by rw [Prove.add_add_ofNat]; exact w2)).bind fun s1 ⟨σ1, F1, r1, B1⟩ ↦ ?_
  have g1 := fun r hr ↦ r1 r hr
  refine (fr_one hp L he okF2 F1 (rg0 F1 hm1) ((g1 .r12 (by simp)).trans H.r12) (by rw [g1 .r15 (by simp), H.r15, Prove.add_add_ofNat]) b0 b1 (by rw [Prove.add_add_ofNat]; exact B1.word hm1 (by omega) w3)
    (by rw [Prove.add_add_ofNat]; exact B1.word hm1 (by omega) w4)).bind fun s2 ⟨σ2, F2, r2, B2⟩ ↦ ?_
  have g2 := fun r hr ↦ (r2 r hr).trans (r1 r hr)
  have B12 := (B1.sub fun x h ↦ List.mem_cons_of_mem _ h).trans B2
  have e14 : BinOp.apply .sub .W64 (reg s2.data .r14) (BitVec.ofNat 64 1) = BitVec.ofNat 64 m := by
    rw [g2 .r14 (by simp), H.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel ..
  have hm64 : m < 2 ^ 64 := by have := ho.cap.isLt; have := H.cap; omega
  refine F2.in_.at_.go hp he [] [] (fun _ ↦ 0) 0 (known := []) (walkOk.ex okF3) trivial trivial (ap_ro (by simp)) trivial trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s3 W _ ↦ ?_, fun s3 W _ ↦ ?_, trivial⟩
  · have hz : decide (BitVec.ofNat 64 m = 0) = false := ((eq_zero_iff _ _ (e14 ▸ W.conds _ (List.mem_singleton_self _)))).symm
    have hz := of_decide_eq_false hz
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero fun e ↦ hz (by rw [e]; rfl)
    have K := W.kf (rs := [.rbx, .rbp, .r12, .r13]) (by simp [toNx, same])
    refine ih m' rfl σ2 s3 ⟨F2.keep he K (by simp) (W.at he F2.in_.at_ (ours0 rfl) (.inl rfl) rfl) fun _ _ _ _ ↦ ⟨id, id⟩, by omega, H.cap, (K.regs .rbx (by simp)).trans ((g2 .rbx (by simp)).trans H.rbx), (K.regs .r12 (by simp)).trans ((g2 .r12 (by simp)).trans H.r12),
      (W.regs (.r14, .bin .sub .W64 (.reg .r14) (.lit 1)) (by simp [toNx])).trans e14, (W.regs (.r15, .bin .add .W64 (.lit 56) (.reg .r15)) (by simp [toNx])).trans ?_, fun u hu ↦ ?_⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 56) (reg s2.data .r15) = _
      rw [g2 .r15 (by simp), H.r15]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, Prove.add_add_ofNat]
      congr 2
    · obtain ⟨a, b, a0, b0, a1, b1, w1, w2, w3, w4⟩ := H.out u hu
      have B3 := B12.trans (W.blocks he F2.in_.at_.run (bl' := foldBs c inP hs hd ho tn gs (t + 1) (m' + 1) ++ foldBlk hs hd ho) (fun b hb ↦ List.mem_append_left _ (List.mem_cons_of_mem _ hb)) fun _ _ _ _ ↦ heap0 rfl)
      exact ⟨a, b, a0, b0, a1, b1, B3.word (hmem _) (by omega) w1, B3.word (hmem _) (by omega) w2, B3.word (hmem _) (by omega) w3, B3.word (hmem _) (by omega) w4⟩
  · have hz : decide (BitVec.ofNat 64 m = 0) = true := ((eq_zero_iff _ _ (e14 ▸ W.conds _ (List.mem_singleton_self _)))).symm
    have hz := congrArg BitVec.toNat (of_decide_eq_true hz)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64] at hz
    obtain rfl : m = 0 := hz
    have K := W.kf (rs := [.rbx, .rbp, .r12, .r13]) (by simp [toNx, same])
    exact .done _ ⟨σ2, F2.keep he K (by simp) (W.at he F2.in_.at_ (ours0 rfl) (.inl rfl) rfl) fun _ _ _ _ ↦ ⟨id, id⟩, (K.regs .rbx (by simp)).trans ((g2 .rbx (by simp)).trans H.rbx)⟩

/-- **The folds' loop.** -/
theorem fr_loop (hp : Placed code k) (L : Lib c S) (he : OEntry c) : ∀ (m t : Nat) {σc : RtState} {st : MachineState}, At709 k c lines inP suP hs hd ho tn gs t m σc st → Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', At720 k c lines inP suP hs hd ho σ' st') st := by
  intro m
  induction m with
  | zero => exact fun t σc st H ↦ fr_step hp L he H fun m' h ↦ absurd h (Nat.succ_ne_zero m').symm
  | succ m ih => exact fun t σc st H ↦ fr_step hp L he H fun m' h σ1 st1 H1 ↦ ih (t + 1) (σc := σ1) (st := st1) (by obtain rfl : m = m' := Nat.succ.inj h; exact H1)

omit [Host] in
/-- The blocks of all groups. -/
theorem foldBs_eq : foldNb (foldY c inP hs hd ho gs) tn = foldBs c inP hs hd ho tn gs 0 gs.length := by
  unfold foldNb foldBs
  rw [show (foldY c inP hs hd ho gs).gs.length = gs.length from List.length_map _, List.range_eq_range']
  rfl

omit [Host] in
/-- A fold's words in the outputs' buffer. -/
theorem foldAt_words {d : DataMem} {p T N : BitVec 64} {ws : Array E} (h : FoldAt d p ws T N) (h0 : ws.size / 8 ≠ 0) : ∃ a b : Nat, a ≠ 0 ∧ b ≠ 0 ∧ a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ WordAt d p 8 a ∧ WordAt d (p + BitVec.ofNat 64 8) 8 T.toNat ∧
    WordAt d (p + BitVec.ofNat 64 24) 8 b ∧ WordAt d (p + BitVec.ofNat 64 32) 8 N.toNat := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := h
  exact ⟨_, _, h0, Nat.mul_ne_zero (by decide) h0, h1.1, h4.1, ProverAsm.Bus.X64.wordAt_of_usizeAt h1, ProverAsm.Bus.X64.wordAt_of_usizeAt h2, ProverAsm.Bus.X64.wordAt_of_usizeAt h4, ProverAsm.Bus.X64.wordAt_of_usizeAt h5⟩

/-- **To the folds' loop**, or past it where there is no group. -/
theorem fr_start (hp : Placed code k) (he : OEntry c) (H : At692 k c lines inP hs hd ho tn gs suP σc st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ m, At709 k c lines inP suP hs hd ho tn gs 0 m σc st') ∨ At720 k c lines inP suP hs hd ho σc st') st := by
  have hR := H.s.in_.at_
  have g := hR.got he (f := "free") (by decide)
  have D := H.s.dat
  have hn64 : gs.length ≤ 64 := Nat.le_trans D.le (Nat.le_trans D.capS.1 D.capS.2)
  have hnT : (BitVec.ofNat 64 gs.length).toNat = gs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsB : (suP, 24 * c.n) ∈ ([(suP, 24 * c.n)] ++ sumBl c inP hs hd ho tn gs) ++ inB inP :: c.mv.taken := by simp
  have eN : foldNb (foldY c inP hs hd ho gs) tn ++ foldBlk hs hd ho = foldBs c inP hs hd ho tn gs 0 gs.length ++ foldBlk hs hd ho := by rw [foldBs_eq]
  have fin : ∀ (j : Nat) (b : Bool) (R : List (Reg64 × Sym)) s1, AtL k c lines ((((suP, 24 * c.n) :: (foldBs c inP hs hd ho tn gs 0 gs.length ++ foldBlk hs hd ho))) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc j s1 →
      Went k c lines (([(suP, 24 * c.n)] ++ sumBl c inP hs hd ho tn gs) ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc (VEnv st.data c.dc [(gotAddr "free", 8)] [1] (vals [suP, BitVec.ofNat 64 c.n, ho.ptr, BitVec.ofNat 64 gs.length]) 0) (toF j b R) st s1 →
      FrS k c lines inP suP hs hd ho (foldBs c inP hs hd ho tn gs 0 gs.length ++ foldBlk hs hd ho) j σc s1 ∧ reg s1.data .rbx = ho.ptr ∧ b = decide (gs.length = 0) := fun j b R s1 H1 W ↦ by
    have K := W.ke (rs := [.r13, .rbp]) rfl (by simp [toF, same])
    refine ⟨⟨H.s.in_.keep he K H1 (fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩), ?_, (K.regs .r13 (by simp)).trans H.s.r13, (K.regs .rbp (by simp)).trans H.s.rbp, ?_⟩, W.regs (.rbx, .var 2) (by simp [toF]), ?_⟩
    · refine ((W.fwKeep (H.s.ws.append H.ws) ).append (W.fws [(728, .reg .rbx, BitVec.ofNat 64 c.n), (736, .var 0, suP), (744, .var 1, BitVec.ofNat 64 c.n)] (by simp [toF]) ⟨H.rbx, rfl, rfl, trivial⟩)).sub ?_
      simp [frWs, sumWs]
    · refine EsF.same (fun i hi ↦ Prove.eAt_of_f192At (H.sums i hi)) (W.blocks he hR.run (bl' := [(suP, 24 * c.n)]) (fun b hb ↦ by rw [List.mem_singleton.mp hb]; exact hsB) fun _ _ _ _ ↦ heap0 rfl) (List.mem_singleton_self _) (Nat.le_refl _)
    · have h := W.conds _ (List.mem_singleton_self _)
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 gs.length) (BitVec.ofNat 64 gs.length)) (BitVec.ofNat 64 0) = b := h
      rw [and_self_ap, cmp_eq_small (by omega) (by decide)] at h
      exact h.symm
  have hsum : ([(suP, 24 * c.n)] ++ sumBl c inP hs hd ho tn gs) ++ inB inP :: c.mv.taken = ((suP, 24 * c.n) :: (foldBs c inP hs hd ho tn gs 0 gs.length ++ foldBlk hs hd ho)) ++ inB inP :: c.mv.taken := by rw [← foldBs_eq]; rfl
  refine hR.go hp he [(gotAddr "free", 8)] [1] (vals [suP, BitVec.ofNat 64 c.n, ho.ptr, BitVec.ofNat 64 gs.length]) 0 (known := []) (walkOk.ex okF0) ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial
    ⟨g.2, H.ws.get 0 rfl, H.ws.get 1 rfl, H.s.ws.get 7 rfl, H.s.ws.get 8 rfl, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s1 W _ ↦ .done _ (.inl ?_), fun s1 W _ ↦ .done _ (.inr ?_), trivial⟩
  · obtain ⟨F, hbx, hb⟩ := fin 709 false _ s1 (hsum ▸ W.at he hR (ours0 rfl) (.inl rfl) rfl) W
    have hne := of_decide_eq_false hb.symm
    obtain ⟨m, hm⟩ : ∃ m, gs.length = m + 1 := Nat.exists_eq_succ_of_ne_zero hne
    have hcap := D.cap_eq
    have hoB : (ho.ptr, 56 * gs.length) ∈ ho.block 56 := by rw [block_of (fun e ↦ by rw [e] at hcap; change 0 = _ at hcap; omega), hcap]; exact List.mem_singleton_self _
    have B := W.blocks he hR.run (bl' := foldBlk hs hd ho) (fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb))) fun _ _ _ _ ↦ heap0 rfl
    have hoB' : (ho.ptr, 56 * gs.length) ∈ foldBlk hs hd ho := List.mem_append_left _ hoB
    refine ⟨m, by rw [← hm]; exact F, by omega, hcap, hbx, W.regs (.r12, .label "free") (by simp [toF]), (W.regs (.r14, .var 3) (by simp [toF])).trans (by rw [← hm]; rfl), (W.regs (.r15, .bin .add .W64 (.var 2) (.lit 32)) (by simp [toF])).trans ?_, fun u hu ↦ ?_⟩
    · show BinOp.apply .add .W64 ho.ptr (BitVec.ofNat 64 32) = _
      simp only [BinOp.apply, low_W64, ext_W64]
    · have hf := D.fold u hu
      have hb : (foldY c inP hs hd ho gs).tB u (tn u).1 ∈ foldNb (foldY c inP hs hd ho gs) tn := List.mem_flatMap.mpr ⟨u, List.mem_range.mpr (by rw [show (foldY c inP hs hd ho gs).gs.length = gs.length from List.length_map _]; exact hu), List.mem_cons_self ..⟩
      have h0 := (hR.run.blocks _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb)))).2.1
      obtain ⟨a, b, a0, b0, a1, b1, w1, w2, w3, w4⟩ := foldAt_words hf fun e ↦ by
        have h0 : 0 < 6216 * (((foldY c inP hs hd ho gs).row u).size / 8) := h0
        rw [e] at h0; exact absurd h0 (by decide)
      rw [show (foldY c inP hs hd ho gs).outA u = ho.ptr + BitVec.ofNat 64 (56 * u) from rfl] at w1 w2 w3 w4
      rw [Prove.add_add_ofNat] at w2 w3 w4
      exact ⟨a, b, a0, b0, a1, b1, B.word hoB' (by omega) w1, B.word hoB' (by omega) w2, B.word hoB' (by omega) w3, B.word hoB' (by omega) w4⟩
  · obtain ⟨F, hbx, hb⟩ := fin 720 true _ s1 (hsum ▸ W.at he hR (ours0 rfl) (.inl rfl) rfl) W
    have h0 := of_decide_eq_true hb.symm
    rw [h0] at F
    exact ⟨F, hbx⟩

/-! ## The three vectors -/

/-- The variables' values before the headers. -/
def hdV (c : OCall) (hs hd ho : VecHdr) : Nat → BitVec 64 := vals [ho.cap, hs.cap, hs.ptr, BitVec.ofNat 64 c.nv, c.ca, hd.cap, hd.ptr]

/-- **A vector is freed**, if its capacity is not zero. -/
theorem free_hdr (hp : Placed code k) (L : Lib c S) (he : OEntry c) {i n z sz : Nat} {v : Sym} {R : List (Reg64 × Sym)} (hw : walkOk [n] i hdS [] [toH1 n R z v, toH2 n R z] = true) {h : VecHdr} {l1 l2 : List Region} (H : FrS k c lines inP suP hs hd ho (l1 ++ (h.block sz ++ l2)) i σc st)
    (hz : hdV c hs hd ho z = h.cap) (hv : v.eval (VEnv st.data c.dc [(gotAddr "free", 8), (c.argP, 8)] [1, 2] (hdV c hs hd ho) (Host.addrOf (k + n)).toBitVec) = h.ptr)
    (hR : (Reg64.r13, Sym.reg .r13) ∈ R ∧ (Reg64.rbp, Sym.reg .rbp) ∈ R) (hcs : (R.all fun p ↦ calleeSaved p.1) = true) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', FrS k c lines inP suP hs hd ho (l1 ++ l2) n σ' st' ∧ ∀ p ∈ R, reg st'.data p.1 = p.2.eval (VEnv st.data c.dc [(gotAddr "free", 8), (c.argP, 8)] [1, 2] (hdV c hs hd ho) (Host.addrOf (k + n)).toBitVec)) st := by
  have hA := H.in_.at_
  have g := hA.got he (f := "free") (by decide)
  have hAR := hA.run.arg_regs he
  have hw3 := hA.run.arg_words he
  refine hA.go hp he [(gotAddr "free", 8), (c.argP, 8)] [1, 2] (hdV c hs hd ho) (Host.addrOf (k + n)).toBitVec (known := []) (walkOk.ex hw) ⟨rfl, rfl, trivial⟩ ⟨g.1, hAR _ (by simp [OCall.argRs]), trivial⟩ (ap_ro (by simp; omega)) trivial
    ⟨g.2, by show WordAt _ (c.argP + BitVec.ofNat 64 0) 8 _; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw3.1, H.ws.get 4 rfl, H.ws.get 0 rfl, H.ws.get 1 rfl, H.in_.ws.get 2 rfl, H.ws.get 2 rfl, H.ws.get 3 rfl, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, argAl_ok0 c, trivial⟩ trivial ⟨rfl, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s1 W _ ↦ ?_, fun s1 W _ ↦ .done _ ?_, trivial⟩
  · have hc : false = decide (h.cap = 0) := hz ▸ eq_zero_iff _ _ (W.conds _ (List.mem_singleton_self _))
    have hB : h.block sz = [(h.ptr, sz * h.cap.toNat)] := block_of (of_decide_eq_false hc.symm)
    rw [hB] at H W hA
    have H1 := W.call he hA (ours0 rfl) (l := "free") (j := n) rfl rfl
    refine (H.free L he (rs := [.r13, .rbp]) (by simp) (by decide) W rfl rfl (fun r hr ↦ ?_) (fun r ↦ rfl) W.reach H1 (W.blocks he hA.run (fun b h ↦ List.mem_append_left _ (List.mem_cons_of_mem _ h)) fun _ _ _ _ ↦ heap0 rfl) ((W.regs (.rdi, v) (List.mem_cons_self ..)).trans hv)).mono
      fun s2 ⟨σ2, F, r2, _⟩ ↦ ⟨σ2, F, fun p hp ↦ (r2 p.1 (List.all_eq_true.mp hcs p hp)).trans (W.regs p (List.mem_cons_of_mem _ hp))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact List.mem_cons_of_mem _ hR.1
    · exact List.mem_cons_of_mem _ hR.2
  · have hc : true = decide (h.cap = 0) := hz ▸ eq_zero_iff _ _ (W.conds _ (List.mem_singleton_self _))
    have hB : h.block sz = [] := by unfold VecHdr.block; rw [of_decide_eq_true hc.symm]; rfl
    rw [hB] at H W hA
    exact ⟨σc, H.keep he (W.kf (rs := [.r13, .rbp]) fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hR.1
      · exact hR.2) (by simp) (W.at he hA (ours0 rfl) (.inl rfl) rfl) fun _ _ _ _ ↦ ⟨id, id⟩, fun p hp ↦ W.regs p hp⟩

/-- **The step sums are made**: from their dispatch's end to the cut of directive `737`. -/
theorem sums_cut (hp : Placed code k) (L : Lib c S) (he : OEntry c) (H : At692 k c lines inP hs hd ho tn gs suP σc st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 737) ∧ ∃ lines' σ', SumsCut c lines' inP suP c.gam c.sp1 c.pf c.h.proof σ' st'.data) st := by
  have hsz := H.size
  have h720 : Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', At720 k c lines inP suP hs hd ho σ' st') st :=
    (fr_start hp he H).bind fun s1 h1 ↦ h1.elim (fun ⟨m, h⟩ ↦ fr_loop hp L he m 0 h) fun h ↦ .done _ ⟨_, h⟩
  refine h720.bind fun s1 ⟨σ1, H1⟩ ↦ ?_
  refine (free_hdr hp L he okH1 (h := ho) (sz := 56) (l1 := []) (l2 := hd.block 24 ++ hs.block 8) H1.s rfl H1.rbx (by simp [same]) (by decide)).bind fun s2 ⟨σ2, H2, _⟩ ↦ ?_
  have H2' : FrS k c lines inP suP hs hd ho (hd.block 24 ++ (hs.block 8 ++ [])) 725 σ2 s2 := by rw [List.append_nil]; exact H2
  refine (free_hdr hp L he okH2 (h := hs) H2' rfl rfl (by simp [rsH2]) (by decide)).bind fun s3 ⟨σ3, H3, r3⟩ ↦ ?_
  refine (free_hdr hp L he okH3 (h := hd) (l1 := []) H3 rfl rfl (by simp [rsH3]) (by decide)).mono fun s4 ⟨σ4, H4, r4⟩ ↦ ⟨H4.in_.at_.pc, lines, σ4, ?_⟩
  have e3 : reg s4.data .rbx = c.ca := (r4 (.rbx, .reg .rbx) (by simp [rsH3])).trans (r3 (.rbx, .var 4) (by simp [rsH2]))
  have e14 : reg s4.data .r14 = BitVec.ofNat 64 c.nv := (r4 (.r14, .reg .r14) (by simp [rsH3])).trans (r3 (.r14, .var 3) (by simp [rsH2]))
  have hA := H4.in_.at_
  have fw : ∀ {o : Nat} {x : BitVec 64}, WordAt s4.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 x.toNat → FW c s4.data o x.toNat := fun h ↦ by show WordAt _ (c.of _) 8 _; rw [of_eq]; exact h
  have fN : ∀ {o n : Nat}, n < 2 ^ 64 → WordAt s4.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 (BitVec.ofNat 64 n).toNat → FW c s4.data o n := fun hn h ↦ by have := fw h; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  obtain ⟨-, -, hn56⟩ := he.n_ge
  have hnv := he.nv_lt
  have hcol : c.col.size < 2 ^ 64 := by rw [he.facts.column]; omega
  have iw := fun {o : Nat} {v : BitVec 64} (i : Nat) (h : (inWs c inP)[i]? = some (o, v)) ↦ H4.in_.ws.get i h
  have sw := fun {o : Nat} {v : BitVec 64} (i : Nat) (h : (frWs c suP hs hd ho)[i]? = some (o, v)) ↦ H4.ws.get i h
  have hgam : EsF s4.data.dmem (c.of 736) 1 fun i ↦ (#[c.gam] : Array E).getD i 0 := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [of_eq, show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl, BitVec.add_zero]
    refine ⟨iw 13 rfl, ?_, ?_⟩
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat]; exact iw 14 rfl
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat]; exact iw 15 rfl
  exact
    { body := ⟨by rw [of_eq]; exact hA.rsp, hA.df, hA.saved, by
        have h := hA.run
        exact h.reorder (List.Perm.swap _ _ _)⟩
      rbx := e3
      rbp := H4.rbp
      r13 := H4.r13
      r14 := e14
      wordsA := ⟨fw (iw 3 rfl), fw (iw 16 rfl), fN (by decide) (iw 10 rfl), fw (iw 11 rfl), fN (by decide) (sw 8 rfl)⟩
      wordsB := ⟨fw (sw 9 rfl), fN hcol (iw 1 rfl), fw (iw 6 rfl), fN (by omega) (iw 7 rfl), fN (by decide) (iw 9 rfl), esAt_arr (xs := #[c.gam]) rfl (of_nw he) hgam, fN (by decide) (iw 12 rfl)⟩
      nv := fN (by omega) (iw 0 rfl)
      sums := ⟨fN (by omega) (sw 5 rfl), fw (sw 6 rfl), fN (by omega) (sw 7 rfl)⟩
      inputs := esAt_arr (inputsT_size c) (hA.run.block_reg he (b := inB inP) (by simp)).2.2.1 H4.in_.ins
      sumsAt := esAt_arr hsz (hA.run.block_reg he (b := (suP, 24 * c.n)) (by simp)).2.2.1 H4.sums
      held := H4.in_.held
      drive := rfl }

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.sums_cut
