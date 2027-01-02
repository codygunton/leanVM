module

public import ProverX64V3Clmul.Whir.SumStrips.RowEval
public import ProverX64V3Clmul.Whir.FnWalk.Div
public import ProverX64V3Clmul.Whir.FnWalk.Copy

/-!
# The sparse transform's second pass: the rows of a strip

- `toRows`: the division of the buffer's length, up to the first row. `rowCopy`: the three parts of a row's copy. `strip`: from a strip's start to the next one.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ofNat_inj conds_mem ev_eq ev_ult ev_ptr add64 sub64 mul64 and64 or64 byte_of_word)
open ProverX64V3Clmul.Whir.RunReplica (tw noOwn at_of sCut stored)

@[expose] public section

/-- **At the start of row `r`.** -/
structure Rw (A : SumAt) (D : SumData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (s r : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends RowG A D c b1 b2 s r g where
  mem : Rd A D c b1 s r d

/-- **At a copy of row `r`**, `n` bytes of it done. -/
structure Cp (A : SumAt) (D : SumData) (c : Claim) (m : MachineData) (S : Nat) (b1 b2 : BitVec 64 × Nat) (s r : Nat) (d0 : DataMem) (n : Nat) (g : Nat → BitVec 64) (d : DataMem) :
    Prop extends CopyG A D c b1 b2 s r g where
  cop : Cop A D m S s r d0 n d

/-- **In the streamed part**, `t` lines done. -/
structure St (A : SumAt) (D : SumData) (c : Claim) (m : MachineData) (S : Nat) (b1 b2 : BitVec 64 × Nat) (s r : Nat) (d0 : DataMem) (t : Nat) (g : Nat → BitVec 64) (d : DataMem) :
    Prop extends Cp A D c m S b1 b2 s r d0 (hd (dst A r s) + 64 * t) g d where
  g70 : g 70 = dst A r s + BitVec.ofNat 64 (hd (dst A r s) + 64 * t)
  g71 : g 71 = src b1 r + BitVec.ofNat 64 (hd (dst A r s) + 64 * t)
  g72 : g 72 = BitVec.ofNat 64 (64 * t)
  g73 : g 73 = BitVec.ofNat 64 (ln (hd (dst A r s)))
  g74 : g 74 = dst A r s + BitVec.ofNat 64 (hd (dst A r s))
  g75 : g 75 = src b1 r + BitVec.ofNat 64 (hd (dst A r s) + 32)
  more : 64 * t < ln (hd (dst A r s))

/-- **After it.** -/
structure Ml (A : SumAt) (D : SumData) (c : Claim) (m : MachineData) (S : Nat) (b1 b2 : BitVec 64 × Nat) (s r : Nat) (d0 : DataMem) (g : Nat → BitVec 64) (d : DataMem) :
    Prop extends Cp A D c m S b1 b2 s r d0 (hd (dst A r s) + ln (hd (dst A r s))) g d where
  g73 : g 73 = BitVec.ofNat 64 (ln (hd (dst A r s)))

/-- **At the last copy, and after it.** -/
structure La (A : SumAt) (D : SumData) (c : Claim) (m : MachineData) (S : Nat) (b1 b2 : BitVec 64 × Nat) (s r : Nat) (d0 : DataMem) (n : Nat) (g : Nat → BitVec 64) (d : DataMem) :
    Prop extends Cp A D c m S b1 b2 s r d0 n g d where
  g76 : g 76 = BitVec.ofNat 64 (hd (dst A r s) + ln (hd (dst A r s)))
  g77 : g 77 = BitVec.ofNat 64 (384 - hd (dst A r s) - ln (hd (dst A r s)))

/-- **A strip's end**: the next strip, or the claim has all its strips. -/
def StripEnd [Host] (A : SumAt) (D : SumData) (c : Claim) (m : MachineData) (S k : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) (b1 b2 : BitVec 64 × Nat) (s : Nat)
    (st : MachineState) : Prop :=
  (s + 1 < c.stop ∧ ∃ g, AT A D c m S k bs d cD (Hd A D c b1 b2 (s + 1)) g st) ∨
    (s + 1 = c.stop ∧ ∃ g, AT A D c m S k bs d cX (fun g d ↦ Buf c b1 b2 g ∧ Kd A D c c.stop d) g st)

end

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d d0 : DataMem} {b1 b2 b : BitVec 64 × Nat} {s r : Nat}

theorem sC1 : Shape L [] [(66, 384)] cC1 := ⟨rfl, rfl, rfl, rfl⟩
theorem sC3 : Shape L [] [(66, 384)] cC3 := ⟨rfl, rfl, rfl, rfl⟩
theorem sN : Shape L [] [(70, 64), (71, 64)] cN := ⟨rfl, rfl, rfl, rfl⟩
theorem sX : Shape L [] [] cX := ⟨rfl, rfl, rfl, rfl⟩

theorem RowG.of {g g' : Nat → BitVec 64} (h : RowG A D c b1 b2 s r g) (e : ∀ i, i < 66 ∨ i = 78 → g' i = g i) : RowG A D c b1 b2 s r g' :=
  ⟨h.toBuf.of fun i hi ↦ e i (by omega), (e 53 (by decide)).trans h.g53, h.ge, h.lt, h.hr, (e 62 (by decide)).trans h.g62, (e 63 (by decide)).trans h.g63, (e 64 (by decide)).trans h.g64,
    (e 65 (by decide)).trans h.g65, (e 78 (by decide)).trans h.g78⟩

theorem CopyG.of {g g' : Nat → BitVec 64} (h : CopyG A D c b1 b2 s r g) (e : ∀ i, i < 70 ∨ i = 78 → g' i = g i) : CopyG A D c b1 b2 s r g' :=
  ⟨h.toRowG.of fun i hi ↦ e i (by omega), (e 66 (by decide)).trans h.g66, (e 67 (by decide)).trans h.g67, (e 68 (by decide)).trans h.g68, (e 69 (by decide)).trans h.g69⟩

/-- An edge without limits writes only the frame. -/
theorem edge_lim {σ : List (Nat × Sym)} {A' B : Cut2} {SS : SState} (h : edge L σ A' B SS = true) : writesWithin SS [(0, 0, L.F)] = true := by
  simp only [edge, edgeOkF, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

/-- A copy's memory, when the stack changes. -/
theorem Cop.stk {n : Nat} {d' : DataMem} [Kraken.Labels] (hcl : Clm A D c m S) (hr : r < D.rows) (h1 : c.start ≤ s) (h2 : s < c.stop) (h : Cop A D m S s r d0 n d) (hn : n ≤ 384)
    (e : ∀ q, ¬ scratchRet m S q → d'.get? q = d.get? q) : Cop A D m S s r d0 n d' := by
  obtain ⟨-, -, hN, hW⟩ := dst_in hcl hr h1 h2
  exact ⟨fun q a1 a2 ↦ (e q a1).trans (h.off q a1 a2), fun i hi ↦ (e _ fun hsc ↦ (hcl.fix_stk hsc).2 (hW _ (by rw [inRange_iff hN, toNat_off hN (by omega)]; omega))).trans (h.copied i hi)⟩

/-- **More bytes of the row.** -/
theorem Cop.more {n e : Nat} {d' : DataMem} [Kraken.Labels] (hcl : Clm A D c m S) (hr : r < D.rows) (h1 : c.start ≤ s) (h2 : s < c.stop) (h : Cop A D m S s r d0 n d) (hn : n + e ≤ 384)
    (off : ∀ q, ¬ scratchRet m S q → ¬ InRange (dst A r s + BitVec.ofNat 64 n) e q → d'.get? q = d.get? q)
    (new : ∀ i < e, d'.get? (dst A r s + BitVec.ofNat 64 (n + i)) = some (rb D s r (n + i))) : Cop A D m S s r d0 (n + e) d' := by
  obtain ⟨-, -, hN, hW⟩ := dst_in hcl hr h1 h2
  have hN' : (dst A r s).toNat + 384 ≤ 2 ^ 64 := hN
  have h0 := toNat_off (a := dst A r s) (n := 385) (i := n) (by have := (dst_in hcl hr h1 h2).2.1; unfold NoWrap; omega) (by omega)
  have hN1 : NoWrap (dst A r s + BitVec.ofNat 64 n) e := by unfold NoWrap; omega
  refine ⟨fun q a1 a2 ↦ (off q a1 fun hi ↦ a2 ?_).trans (h.off q a1 a2), fun i hi ↦ ?_⟩
  · rw [inRange_iff hN1] at hi
    rw [inRange_iff hN]; omega
  · by_cases hc : i < n
    · refine (off _ (fun hsc ↦ (hcl.fix_stk hsc).2 (hW _ ?_)) fun hi ↦ ?_).trans (h.copied i hc)
      · rw [inRange_iff hN, toNat_off hN (by omega)]; omega
      · have hx := toNat_off hN (i := i) (by omega)
        rw [inRange_iff hN1] at hi; omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hc)
      exact new j (by omega)

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k kr : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- The constants at a cut. -/
theorem cons_at {B : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AT A D c m S k bs d B P g st) : g 36 = BitVec.ofNat 64 16 ∧ g 38 = A.kept ∧ g 39 = BitVec.ofNat 64 1024 :=
  ⟨hA.p.con 36 (by decide) (show 36 < 40 by decide), hA.p.con 38 (by decide) (show 38 < 40 by decide), hA.p.con 39 (by decide) (show 39 < 40 by decide)⟩

omit [Host] in
/-- No row is left of `q` elements. -/
theorem noRow_eval [Kraken.Labels] {env : Env} {q : Sym} {n : Nat} (h36 : env.vars 36 = BitVec.ofNat 64 16) (h : q.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (noRow q).eval env = decide (n < 16) := by
  show (!(SBool.cmp .ult .W64 _ _).eval _ && !(SBool.cmp .eq .W64 _ _).eval _) = _
  rw [ev_ult, ev_eq, h]
  show (!decide ((env.vars 36).toNat < _) && !decide (env.vars 36 = _)) = _
  rw [h36, toNat_ofNat_of hn, toNat_ofNat_of (by decide)]
  have e : (BitVec.ofNat 64 16 = BitVec.ofNat 64 n) ↔ 16 = n := ⟨fun q ↦ ofNat_inj (by decide) hn q, fun q ↦ by rw [q]⟩
  simp only [e]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

section
variable (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (T : Two A D b1 b2 bs)
include hp hcl hsg T

/-- **From the sum to the first row.** -/
theorem toRows (hA : AT A D c m S k bs d cS (Sm A D c b1 b2 s (2 ^ D.R - 1)) g st) :
    Eventually (Tr rt A D c ids tb m S bs) (fun st ↦ ∃ g, AT A D c m S k bs d cR (Rw A D c b1 b2 s 0) g st) st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  obtain ⟨r0, r50⟩ := hcl.rows
  have eE : El D = D.rows * 16 := rfl
  have hl := step_lift (rt := rt) (ids := ids) (tb := tb) (A := A) (D := D) (c := c) (m := m) (S := S) (bs := bs) (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))
  -- what stays when only the stack changes
  have keep : ∀ {g g' : Nat → BitVec 64} {d1 d2 : DataMem}, Sm A D c b1 b2 s (2 ^ D.R - 1) g d1 → (∀ i < 56, g' i = g i) → (∀ q, ¬ scratch m S q → d2.get? q = d1.get? q) →
      Sm A D c b1 b2 s (2 ^ D.R - 1) g' d2 := fun h eg e ↦ by
    have hq : ∀ q, ¬ scratchRet m S q → _ := fun q h' ↦ e q fun h'' ↦ h' (LibcWitness.scratch_scratchRet h'')
    have n1 := T.n1
    exact ⟨h.toHd.of eg (hcl.keepB hsg T.m1 h.done (Nat.le_of_lt h.lt) fun q a1 _ ↦ hq q a1), h.sum.keep (hsg.blk b1 T.m1).1 (by omega) fun q hi ↦ hq q ((hsg.blk b1 T.m1).2 q hi).2.2.2⟩
  have noLim : ∀ {env : Env} {q : BitVec 64}, ¬ InLim env [] q := by rintro _ _ ⟨_, h, _⟩; cases h
  have h36 := (cons_at hA).1
  have hn := nS_at hA
  -- to the division
  refine Eventually.bindR (P := fun st ↦ ∃ g b, (b = true → El D < 2 ^ 32) ∧ AT A D c m S k bs d (if b then cS32 else cS64) (Sm A D c b1 b2 s (2 ^ D.R - 1)) g st) ?_
    fun st1 ⟨g1, b, hb, h1⟩ ↦ ?_
  · refine walkAt hl hp hok hC sCut hA (by simp) noOwn wS (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with (h1 | ⟨⟨h1, rfl⟩, hk⟩) | ⟨rfl, hk⟩
    · have h := conds_mem hcs h1
      rw [noStrip, null_eval] at h
      have h : g 36 = 0 := of_decide_eq_true h
      rw [h36] at h; exact absurd h (by decide)
    · refine .done _ ⟨_, true, fun _ ↦ ?_, step (B := cS32) hok hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
        fun hsm ↦ keep hA.p.p (fun _ _ ↦ rfl) fun q h ↦ hsm q h noLim⟩
      have h := conds_mem hcs h1
      rw [narrowS, ev_eq] at h
      have h : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (nS.eval (cS.envAt k g st.data)) (g 36)) (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 := of_decide_eq_true h
      rw [or64, ChunkWalk.shr64 _ (by decide), hn, h36] at h
      have h := congrArg BitVec.toNat h
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, toNat_ofNat_of (by omega), toNat_ofNat_of (by decide), Nat.shiftRight_eq_div_pow] at h
      have h1 : El D ≤ El D ||| 16 := Nat.left_le_or
      have h : (El D ||| 16) / 2 ^ 32 = 0 := h
      omega
    · exact .done _ ⟨_, false, fun h ↦ (by cases h), step (B := cS64) hok hC hA sCut noOwn sCut hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
        fun hsm ↦ keep hA.p.p (fun _ _ ↦ rfl) fun q h ↦ hsm q h noLim⟩
  -- the division
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k bs d (cT 425) (fun g d ↦ Sm A D c b1 b2 s (2 ^ D.R - 1) g d ∧ g 61 = BitVec.ofNat 64 0) g st) ?_ fun st2 ⟨g2, h2⟩ ↦ ?_
  · have hr : (El D) % 16 = 0 := by omega
    have dv := divG (P' := fun g d ↦ Sm A D c b1 b2 s (2 ^ D.R - 1) g d ∧ g 61 = BitVec.ofNat 64 0) (B := cT (if b then 425 else 419)) (sN := nS) (sD := .var 36) (N := El D) (D := 16) (b32 := b) hp hl hok hC
      (by cases b <;> exact sCut) sCut (by decide) (show 40 ≤ 50 by decide) rfl rfl (by cases b <;> rfl) (by have := div_rows b; cases b <;> exact this) (by decide) (by decide) (by omega)
      (fun e ↦ ⟨by decide, hb e⟩) (fun g d j v hj q ↦ keep q (fun i hi ↦ setG_ne (by omega)) fun _ _ ↦ rfl)
      (fun g' e ↦ ⟨nS_eval ((e 35 (by decide)).trans (h1.p.con 35 (by decide) (show 35 < 40 by decide))) ((e 36 (by decide)).trans (cons_at h1).1), (e 36 (by decide)).trans (cons_at h1).1⟩)
      (fun g d d' q _ e hs ↦ ⟨keep q (fun _ _ ↦ rfl) hs, by rw [e, hr]⟩) h1
    cases b with
    | true => exact dv
    | false =>
      refine Eventually.bindR dv fun st2 ⟨g2, h2⟩ ↦ ?_
      have h2 : AT A D c m S k bs d (cT 419) (fun g d ↦ Sm A D c b1 b2 s (2 ^ D.R - 1) g d ∧ g 61 = BitVec.ofNat 64 0) g2 st2 := h2
      refine walkAt hl hp hok hC sCut h2 (by simp) noOwn wT419 (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
      · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
      obtain ⟨i, hs, hk⟩ := at_of hk
      have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨rfl, hk⟩ := hk
      exact .done _ ⟨_, step (B := cT 425) hok hC h2 sCut noOwn sCut hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
        fun hsm ↦ ⟨keep h2.p.p.1 (fun _ _ ↦ rfl) fun q h ↦ hsm q h noLim, h2.p.p.2⟩⟩
  -- the first row
  obtain ⟨hP, g61⟩ := h2.p.p
  have hn2 := nS_at h2
  have left : leftS.eval ((cT 425).envAt k g2 st2.data) = BitVec.ofNat 64 (El D) := by
    show BinOp.apply .sub .W64 (nS.eval _) (g2 61) = _
    rw [hn2, g61, sub64]; exact BitVec.sub_zero _
  refine walkAt hl hp hok hC sCut h2 (by simp) noOwn wT425 (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i, hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with h1 | ⟨rfl, hk⟩
  · have h := (noRow_eval (cons_at h2).1 left (by omega)).symm.trans (conds_mem hcs h1)
    have := of_decide_eq_true h; omega
  have lo : ∀ i < 56, gOf σT ((cT 425).envAt k g2 st2.data) i = g2 i := fun i hi ↦
    ChunkWalk.gOf_none (by simp [σT, List.lookup, beq_eq_false_iff_ne.mpr (show i ≠ 62 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 63 by omega),
      beq_eq_false_iff_ne.mpr (show i ≠ 64 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 65 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 78 by omega)])
  have e0 : src b1 0 = b1.1 := BitVec.add_zero _
  exact .done _ ⟨_, step (B := cR) hok hC h2 sCut noOwn sCut hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
    fun hsm ↦ let h := keep hP lo fun q h ↦ hsm q h noLim
      ⟨⟨h.toBuf, h.g53, h.ge, h.lt, r0, rfl, by rw [e0]; exact hP.g40, left.trans (by rw [Nat.sub_zero]), rfl, by
        rw [e0]; show BinOp.apply .add .W64 (g2 40) (BitVec.ofNat 64 32) = _; rw [add64, hP.g40]⟩, h.done, h.sum, fun r' h ↦ absurd h (Nat.not_lt_zero _)⟩⟩

/-! ## A row's copy -/

omit hp hcl hsg T in
/-- **The streamed part's places**, as its cut says them. -/
theorem cN_al {h t : Nat} (g : Nat → BitVec 64) (d' : MachineData) (g70 : g 70 = dst A r s + BitVec.ofNat 64 (h + 64 * t)) (g71 : g 71 = src b1 r + BitVec.ofNat 64 (h + 64 * t))
    (g72 : g 72 = BitVec.ofNat 64 (64 * t)) (g74 : g 74 = dst A r s + BitVec.ofNat 64 h) (g75 : g 75 = src b1 r + BitVec.ofNat 64 (h + 32)) :
    ∀ q ∈ cN.aliases, q.1.eval (cN.envAt k g d') = (cN.envAt k g d').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have e13 : (cN.envAt k g d').base 13 = g 70 := Env.base_eq (env := cN.envAt k g d') (sN.own_get (i := 0) rfl g)
  have e14 : (cN.envAt k g d').base 14 = g 71 := Env.base_eq (env := cN.envAt k g d') (sN.own_get (i := 1) rfl g)
  have hq : q ∈ [(Sym.bin .add .W64 (.var 74) (.var 72), 13, (0 : Int)), (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 74) (.var 72)), 13, 32),
    (.bin .add .W64 (.var 75) (.var 72), 14, 32)] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show BinOp.apply .add .W64 (g 74) (g 72) = (cN.envAt k g d').base 13 + BitVec.ofNat 64 0
    rw [e13, add64, g74, g72, g70, add_ofNat_add, add_ofNat_add]; rfl
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (g 74) (g 72)) = (cN.envAt k g d').base 13 + BitVec.ofNat 64 32
    rw [e13, add64, add64, g74, g72, g70, add_ofNat_add, BitVec.add_comm]
  · show BinOp.apply .add .W64 (g 75) (g 72) = (cN.envAt k g d').base 14 + BitVec.ofNat 64 32
    rw [e14, add64, g75, g72, g71, add_ofNat_add, add_ofNat_add]; congr 2; omega

omit hp hcl hsg T in
theorem cN_bd {a : BitVec 64} (g : Nat → BitVec 64) (d' : MachineData) (g70 : g 70 = a) (h : a.toNat % 64 = 0) : ∀ q ∈ cN.bounds, (q.1.eval (cN.envAt k g d')).toNat < q.2 := by
  intro q hq
  have hq : q ∈ [alignFact 13 32] := hq
  rw [List.mem_singleton] at hq
  subst hq
  refine ChunkWalk.align_eval (e := 5) (by decide) ?_
  have e13 : (cN.envAt k g d').base 13 = g 70 := Env.base_eq (env := cN.envAt k g d') (sN.own_get (i := 0) rfl g)
  show ((cN.envAt k g d').base 13).toNat % 2 ^ 5 = 0
  rw [e13]
  show (g 70).toNat % 2 ^ 5 = 0
  rw [g70]; omega

omit hp hsg T in
/-- The row's region at the first copy. -/
theorem own66 {g : Nat → BitVec 64} (hr : r < D.rows) (h1 : c.start ≤ s) (h2 : s < c.stop) (h : g 66 = dst A r s) : OwnOk (CX A D c m S bs d) [(66, 384)] g :=
  own1 (by rw [h, ← BitVec.add_zero (dst A r s)]; exact dst_reg (o := 0) hcl hr h1 h2 (by decide) (by decide))

/-- **A copy by `memcpy`** of `e` bytes of the row from byte `n` on, with the row's region at the ghost `66`. -/
theorem rowCpy {B B' : Cut2} {nS dS sS : Sym} (hS : 368 + rt.budget ≤ S) (hr : r < D.rows) (h1 : c.start ≤ s) (h2 : s < c.stop) (hR : Rd A D c b1 s r d0) {P P' : (Nat → BitVec 64) → DataMem → Prop}
    (hA : AT A D c m S k bs d B P g st) (hsA : Shape L [] [(66, 384)] B) (hsB : Shape L [] [(66, 384)] B') (hri : B.ret = B'.i) (hrun : walkOf B (okCopy B B' nS dS sS) = true)
    (hal : B'.aliases = []) (hbd : B'.bounds = []) (g66 : g 66 = dst A r s) {n e : Nat} (hn : n + e ≤ 384) (hc : Cop A D m S s r d0 n st.data.dmem)
    (en : nS.eval (B.envAt k g st.data) = BitVec.ofNat 64 e) (ed : dS.eval (B.envAt k g st.data) = dst A r s + BitVec.ofNat 64 n)
    (es : sS.eval (B.envAt k g st.data) = src b1 r + BitVec.ofNat 64 n) (hP : ∀ d', Cop A D m S s r d0 (n + e) d' → P' g d') :
    Eventually (Tr rt A D c ids tb m S bs) (AT A D c m S k bs d B' P' g) st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  have hl := step_lift (rt := rt) (ids := ids) (tb := tb) (A := A) (D := D) (c := c) (m := m) (S := S) (bs := bs) (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))
  have hmc := call_lift (rt := rt) (ids := ids) (tb := tb) (A := A) (D := D) (c := c) (m := m) (S := S) (bs := bs) (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))
  obtain ⟨d1, d2, hN, hW⟩ := dst_in hcl hr h1 h2
  obtain ⟨s1, s2, hN1, hB⟩ := src_in hsg T.m1 T.n1 hr
  have hap := row_apart hcl hsg T.m1 T.n1 hr h1 h2
  have hO : OwnOk (CX A D c m S bs d) [(66, 384)] g := own66 hcl hr h1 h2 g66
  have hfb : (g 17).toNat + 368 = (rspOf m).toNat := hok.fb hA.fixed
  have h16 := hcl.h16
  have t1 : (dst A r s + BitVec.ofNat 64 n).toNat = (dst A r s).toNat + n := by rw [BitVec.toNat_add, toNat_ofNat_of (by omega)]; omega
  have t2 : (src b1 r + BitVec.ofNat 64 n).toNat = (src b1 r).toNat + n ∨ e = 0 := by
    by_cases he : e = 0
    · exact .inr he
    · exact .inl (toNat_off hN1 (by omega))
  refine walkAt hl hp hok hC hsA hA (by simp) hO hrun (fun lf hk ↦ ?_) fun lf st1 hk hm hcs hpc ↦ ?_
  · unfold okCopy at hk
    split at hk
    · rename_i l i' hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [hs, hk.1.1.1.1.1.2]
      exact congrArg (fun r ↦ (Host.addrOf (k + r)).toBitVec) hri
    · cases hk
  unfold okCopy at hk
  split at hk
  swap
  · cases hk
  rename_i l i' hs
  rw [hs] at hpc
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hco⟩, hrsp⟩, hrdi⟩, hrsi⟩, hrdx⟩ := hk
  have h0 : (B.envAt k g st.data).regions[0]? = some (g 17, 376) := by
    show (B.regions g)[0]? = _
    rw [Cut.regions_get, hsA.rs]; rfl
  have r1 : rspOf st1.data = g 17 := by
    refine (hm.regs .rsp _ hrsp).trans ((ev_ptr (env := B.envAt k g st.data) (r := 0) (o := 0)).trans ?_)
    rw [Env.base_eq (env := B.envAt k g st.data) h0]
    exact BitVec.add_zero _
  have stkd : (dst A r s).toNat + 384 ≤ (g 17).toNat ∨ (g 17).toNat + 8 ≤ (dst A r s).toNat := by
    -- the row's bytes are off the stack
    have out : ∀ i < 384, ¬ ((g 17).toNat ≤ (dst A r s).toNat + i ∧ (dst A r s).toNat + i < (g 17).toNat + 8) := fun i hi hx ↦ by
      have e1 := toNat_off hN hi
      refine (hcl.fix_stk (q := dst A r s + BitVec.ofNat 64 i) ((hok.scrR _).2 ?_)).2 (hW _ (by rw [inRange_iff hN, e1]; omega))
      have hrm : (rspOf (CX A D c m S bs d).m0).toNat = (rspOf m).toNat := rfl
      have hSx : (CX A D c m S bs d).S = S := rfl
      rw [e1, hrm, hSx]; omega
    by_cases hx : (dst A r s).toNat + 384 ≤ (g 17).toNat
    · exact .inl hx
    · refine .inr (Classical.byContradiction fun hy ↦ ?_)
      by_cases hz : (g 17).toNat ≤ (dst A r s).toNat
      · exact out 0 (by decide) (by omega)
      · exact out ((g 17).toNat - (dst A r s).toNat) (by omega) (by omega)
  refine Eventually.monoR (memcpyL (M := P') (B := B') (n := e) (dst := dst A r s + BitVec.ofNat 64 n) (src := src b1 r + BitVec.ofNat 64 n) hok hC hmc (show 368 + rt.budget ≤ S from hS) (by omega) hA hsA hsB (by simp) hO hm hpc rfl
    (r := 0) (p := (66, 384)) rfl hco r1 ((hm.regs .rdi _ hrdi).trans ed) ((hm.regs .rsi _ hrsi).trans es) (by rw [show reg st1.data .rdx = _ from (hm.regs .rdx _ hrdx).trans en]; exact toNat_ofNat_of (by omega))
    (fun i hi ↦ ?_) (by unfold NoWrap; omega) ?_ (fun i hi ↦ .inr (.inr ⟨b1, T.m1, hB _ ?_⟩)) ?_ (fun _ ↦ by rw [t1]; omega) (fun _ q hq ↦ by rw [hal] at hq; cases hq)
    (fun _ q hq ↦ by rw [hbd] at hq; cases hq) fun d' hn' ho' ↦ hP d' ?_) fun _ h ↦ h
  · show InRange (g 66) 384 _
    rw [g66, add_ofNat_add, inRange_iff hN, toNat_off hN (by omega)]; omega
  · rcases t2 with t2 | rfl
    · unfold NoWrap; omega
    · exact Nat.le_of_lt (BitVec.isLt _)
  · rw [add_ofNat_add, inRange_iff hN1, toNat_off hN1 (by omega)]; omega
  · unfold Apart at hap ⊢
    rcases t2 with t2 | rfl
    · omega
    · exact (Nat.le_total (dst A r s + BitVec.ofNat 64 n).toNat (src b1 r + BitVec.ofNat 64 n).toNat).imp id id
  · refine hc.more hcl hr h1 h2 hn (fun q a1 a2 ↦ ho' q (fun h ↦ a1 (LibcWitness.scratch_scratchRet h)) a2) fun i hi ↦ ?_
    have := hn' i hi
    rw [add_ofNat_add, add_ofNat_add] at this
    rw [this]
    exact src_byte hcl hsg T.m1 T.n1 hr h1 h2 hR hc (by omega)

omit hp in
/-- The two regions of a line. -/
theorem lineOwn {g : Nat → BitVec 64} {x : Nat} (hr : r < D.rows) (h1 : c.start ≤ s) (h2 : s < c.stop) (e1 : g 70 = dst A r s + BitVec.ofNat 64 x)
    (e2 : g 71 = src b1 r + BitVec.ofNat 64 x) (hx : x + 64 ≤ 384) : OwnOk (CX A D c m S bs d) [(70, 64), (71, 64)] g := by
  obtain ⟨-, -, hN, -⟩ := dst_in hcl hr h1 h2
  obtain ⟨-, -, hN1, -⟩ := src_in hsg T.m1 T.n1 hr
  have hap := row_apart hcl hsg T.m1 T.n1 hr h1 h2
  have N1 := (hsg.blk b1 T.m1).1
  have n1 := T.n1
  have eE : El D = D.rows * 16 := rfl
  refine ⟨fun p hp ↦ ?_, List.pairwise_pair.mpr ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show Reg _ (g 70) 64
      rw [e1]; exact dst_reg hcl hr h1 h2 (by decide) hx
    · show Reg _ (g 71) 64
      rw [e2]; unfold src; rw [add_ofNat_add]; exact blkReg T.m1 N1 (by decide) (by omega)
  · show Apart (g 70) 64 (g 71) 64
    unfold Apart at hap ⊢
    rw [e1, e2, toNat_off hN (by omega), toNat_off hN1 (by omega)]; omega

/-- **A turn of the streamed part** and the rest of it. -/
theorem stream (hR : Rd A D c b1 s r d0) : ∀ n t g st, 64 * (t + n + 1) = ln (hd (dst A r s)) → AT A D c m S k bs d cN (St A D c m S b1 b2 s r d0 t) g st →
    Eventually (Tr rt A D c ids tb m S bs) (fun st ↦ ∃ g, AT A D c m S k bs d cM (Ml A D c m S b1 b2 s r d0) g st) st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  have hl := step_lift (rt := rt) (ids := ids) (tb := tb) (A := A) (D := D) (c := c) (m := m) (S := S) (bs := bs) (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))
  have hh := hd_lt (dst A r s)
  have hln : ln (hd (dst A r s)) + hd (dst A r s) ≤ 384 := by show (384 - hd (dst A r s)) / 64 * 64 + _ ≤ _; omega
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro t g st hnt hA
    have hP := hA.p.p
    obtain ⟨d1, d2, hN, hW⟩ := dst_in hcl hP.hr hP.ge hP.lt
    obtain ⟨s1, s2, hN1, hB⟩ := src_in hsg T.m1 T.n1 hP.hr
    have hap := row_apart hcl hsg T.m1 T.n1 hP.hr hP.ge hP.lt
    have hx : hd (dst A r s) + 64 * t + 64 ≤ 384 := by omega
    have hO := lineOwn hcl hsg T hP.hr hP.ge hP.lt hP.g70 hP.g71 hx
    have h13 : (cN.envAt k g st.data).regions[13]? = some (g 70, 64) := sN.own_get (i := 0) rfl g
    have h14 : (cN.envAt k g st.data).regions[14]? = some (g 71, 64) := sN.own_get (i := 1) rfl g
    refine walkAt hl hp hok hC sCut hA (by simp) hO wN (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨hst, hk⟩ := hk
    have lim : ∀ q ∈ [(13, 0, 64)], ∀ b' n', (cN.regions g)[q.1]? = some (b', n') → q.2.2 ≤ n' := fun q hq b' n' h ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (h13.symm.trans h))
      exact Nat.le_refl _
    have v70 : (g 70).toNat = (dst A r s).toNat + (hd (dst A r s) + 64 * t) := by rw [hP.g70, toNat_off hN (by omega)]
    -- the line's bytes
    have hcop : (∀ q, ¬ scratch m S q → ¬ InLim (cN.envAt k g st.data) [(13, 0, 64)] q → st'.data.dmem.get? q = st.data.dmem.get? q) →
        Cop A D m S s r d0 (hd (dst A r s) + 64 * t + 64) st'.data.dmem := fun hsm ↦ by
      refine hP.cop.more hcl hP.hr hP.ge hP.lt hx (fun q a1 a2 ↦ hsm q (fun h ↦ a1 (LibcWitness.scratch_scratchRet h)) fun hlm ↦ a2 ?_) fun i hi ↦ ?_
      · have := inLim13 sCut hlm
        have e := toNat_off hN (i := hd (dst A r s) + 64 * t) (by omega)
        rw [inRange_iff (by rw [e]; omega), e]; omega
      · have h1 := stored hm h13 hst (by decide) (s := i / 8) (o := i % 8) (by omega) (Nat.mod_lt i (by decide))
        rw [hP.g70, add_ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at h1
        rw [h1]
        have src8 : ∀ o < 8, st.data.dmem.get? (src b1 r + BitVec.ofNat 64 (hd (dst A r s) + 64 * t + 8 * (i / 8)) + BitVec.ofNat 64 o) =
            some (rb D s r (hd (dst A r s) + 64 * t + 8 * (i / 8) + o)) := fun o ho ↦ by
          rw [add_ofNat_add]
          exact src_byte hcl hsg T.m1 T.n1 hP.hr hP.ge hP.lt hR hP.cop (by omega)
        have hW8 : WordAt st.data.dmem (src b1 r + BitVec.ofNat 64 (hd (dst A r s) + 64 * t + 8 * (i / 8))) 8
            (wordOf st.data.dmem (src b1 r + BitVec.ofNat 64 (hd (dst A r s) + 64 * t + 8 * (i / 8))) 8) := ⟨fun o ho ↦ by rw [src8 o ho]; rfl, rfl⟩
        have hv : (Sym.load 14 (8 * (i / 8)) 8).eval (cN.envAt k g st.data) = BitVec.ofNat 64 (wordOf st.data.dmem (src b1 r + BitVec.ofNat 64 (hd (dst A r s) + 64 * t + 8 * (i / 8))) 8) := by
          refine ChunkWalk.load_word (b := src b1 r + BitVec.ofNat 64 (hd (dst A r s) + 64 * t + 8 * (i / 8))) ?_ ?_
          · rw [Env.base_eq (env := cN.envAt k g st.data) h14, hP.g71, add_ofNat_add]
          · rw [toNat_ofNat_of (ChunkWalk.word_lt hW8)]; exact hW8
        refine (congrArg (fun v ↦ some (byteOf v (i % 8))) hv).trans ?_
        show some (byteOf (BitVec.ofNat 64 _) _) = _
        rw [← byte_of_word hW8 (toNat_ofNat_of (ChunkWalk.word_lt hW8)) (Nat.mod_lt i (by decide)), src8 _ (Nat.mod_lt i (by decide))]
        congr 2; omega
    have hmo : moreN.eval (cN.envAt k g st.data) = decide (64 * t + 64 < ln (hd (dst A r s))) := by
      rw [moreN, ev_ult]
      show decide ((BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 72)).toNat < (g 73).toNat) = _
      rw [add64, hP.g72, hP.g73, ← BitVec.ofNat_add, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), Nat.add_comm]
  · rcases hk with ⟨⟨h1, -⟩, -⟩ | ⟨⟨-, rfl⟩, hk⟩
    · have := of_decide_eq_true (hmo.symm.trans (conds_mem hcs h1)); omega
    · refine .done _ ⟨_, step (B := cM) hok hC hA sCut hO sCut hm hpc hk lim (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hsm ↦ ?_⟩
      have h := hcop hsm
      rw [show hd (dst A r s) + 64 * t + 64 = hd (dst A r s) + ln (hd (dst A r s)) by omega] at h
      exact ⟨⟨hP.toCopyG, h⟩, hP.g73⟩
  · rcases hk with ⟨⟨-, rfl⟩, hk⟩ | ⟨⟨h1, -⟩, -⟩
    · have lo : ∀ i, i < 70 ∨ 72 < i → gOf σN' (cN.envAt k g st.data) i = g i := fun i hi ↦
        ChunkWalk.gOf_none (by simp [σN', List.lookup, beq_eq_false_iff_ne.mpr (show i ≠ 70 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 71 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 72 by omega)])
      have q70 : gOf σN' (cN.envAt k g st.data) 70 = dst A r s + BitVec.ofNat 64 (hd (dst A r s) + 64 * (t + 1)) := by
        show BinOp.apply .add .W64 (g 70) (BitVec.ofNat 64 64) = _
        rw [add64, hP.g70, add_ofNat_add]; rfl
      have q71 : gOf σN' (cN.envAt k g st.data) 71 = src b1 r + BitVec.ofNat 64 (hd (dst A r s) + 64 * (t + 1)) := by
        show BinOp.apply .add .W64 (g 71) (BitVec.ofNat 64 64) = _
        rw [add64, hP.g71, add_ofNat_add]; rfl
      have q72 : gOf σN' (cN.envAt k g st.data) 72 = BitVec.ofNat 64 (64 * (t + 1)) := by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g 72) = _
        rw [add64, hP.g72, ← BitVec.ofNat_add]; congr 1; omega
      have hO' := lineOwn hcl hsg T hP.hr hP.ge hP.lt q70 q71 (by omega)
      exact ih (t + 1) _ _ (by omega) (step (B := cN) hok hC hA sCut hO sCut hm hpc hk lim (by simp) hO'
        (cN_al _ _ q70 q71 q72 ((lo 74 (by decide)).trans hP.g74) ((lo 75 (by decide)).trans hP.g75)) (cN_bd _ _ q70 (by rw [toNat_off hN (by omega)]; unfold hd; omega)) fun hsm ↦
          ⟨⟨hP.toCopyG.of fun i hi ↦ lo i (by omega), hcop hsm⟩, q70, q71, q72, (lo 73 (by decide)).trans hP.g73, (lo 74 (by decide)).trans hP.g74, (lo 75 (by decide)).trans hP.g75, by omega⟩)
    · have := of_decide_eq_false (hmo.symm.trans (conds_mem hcs h1)); omega

end

end

end

end ProverX64V3Clmul.Whir.SumStrips
