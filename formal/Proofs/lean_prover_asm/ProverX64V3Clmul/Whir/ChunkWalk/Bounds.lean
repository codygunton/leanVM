module

public import ProverX64V3Clmul.Whir.ChunkWalk.Kit
public import ProverX64V3Clmul.Whir.ChunkWalk.Words
public import ProverAsm.Runtime.LibcWitness.Pool

/-!
# The bounds of a chunk, and the loop over a claim's chunks

- `bounds`: from a chunk's start the code counts the chunks (`⌈n / w⌉`, by a division of 64 or of 32 bits) and finds the chunk among them: the two panics,
  a zero width and a chunk past the last, are not reached. `BoundsCode` is what the code gives by computation.
- `turns`: a job's three runs as `ChunkJob.Turns` takes them.

The ghosts are the same in every job: `24` the width, `25` the length, `50` the chunk, `60` and `61` the division's results.
-/

namespace ProverX64V3Clmul.Whir.ChunkWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks
open ProverAsm.Statement.Commit (KsAt)

@[expose] public section

/-- The count of chunks, `q + 1 - [r = 0]` (`cmpq $1, %rdx`, `sbbq $-1, %rax`). -/
def cntS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 60) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 61) (.lit 1)) (.lit 1) (.lit 0))

/-- The chunk's first element `w t`, and its length `min (n - w t) w`, as the code computes them. -/
def wtS : Sym := .bin .mul .W64 (.var 24) (.var 50)
def restS : Sym := .bin .sub .W64 (.var 25) wtS
def lenS : Sym := .ite (.not (.cmp .ult .W64 restS (.var 24))) (.var 24) restS

def wZero : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 24) (.var 24)) (.lit 0)
def hZero : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 25) (.var 24)) (.lit 32)) (.lit 0)

/-- The leaf of a walk at `i` with conditions `cs`, and its check. -/
def leafAt (lv : Option (List Leaf)) (ok : Leaf → Bool) : Bool :=
  match lv with
  | some lv => lv.all ok
  | none => false

/-- **What the code of a chunk's bounds is**, from `H` to `C`: the divisions' cuts `D` and `Q` of 64 and 32 bits, the divisor's register. The cuts may
have regions `ws` of the claim's stack besides the frame. -/
structure BoundsCode (L : Lay) (code : List Directive) (ws : List (Nat × Nat) := []) (cut32 : Bool := true) where
  cuts : List Nat
  H : Cut2
  D : Bool → Cut2
  Q : Bool → Cut2
  C : Cut2
  r : Reg64
  sH : ShapeL L [] ws H
  sD : ∀ b, ShapeL L [] ws (D b)
  sQ : ∀ b, ShapeL L [] ws (Q b)
  sC : ShapeL L [] ws C
  free : ∀ b, (D b).aliases = [] ∧ (D b).bounds = [] ∧ (Q b).aliases = [] ∧ (Q b).bounds = [] ∧ (Q b).i = (D b).i + 1
  freeC : C.aliases = [] ∧ C.bounds = []
  /-- From the chunk's start, the width is not zero, and the two numbers are below `2^32` or not. -/
  wH : leafAt (run code (jumpTable code) cuts H.i H.S) (fun lf ↦ match lf.stop with
    | .at i => lf.conds.contains (wZero, true) ||
        (lf.conds.contains (hZero, false) && i == (D false).i && edgeS L [] ws [] H (D false) lf.S) ||
        (lf.conds.contains (hZero, true) && i == (D true).i && edgeS L [] ws [] H (D true) lf.S)
    | _ => false) = true
  /-- After the division, the chunk is one of the count's. -/
  wQ : ∀ b, leafAt (run code (jumpTable code) cuts (Q b).i (Q b).S) (fun lf ↦ match lf.stop with
    | .at i => lf.conds.contains (.cmp .ult .W64 (.var 50) cntS, false) || lf.conds.contains (.not (.cmp .ult .W64 (.var 50) cntS), true) ||
        (i == C.i && edgeS L [] ws [] (Q b) C lf.S)
    | _ => false) = true
  /-- The division. -/
  div : ∀ b, code[(D b).i]? = some (divDir (if b then .W32 else .W64) r) ∧ edgeB L [] (D b) (Q b) (afterDiv 60 61 (D b).S) = true ∧
    stFree (some 60) (D b).S = true ∧ stFree (some 61) (D b).S = true ∧ (D b).S.reg .rdx = some (.lit 0) ∧
    (D b).S.reg .rax = some (if cut32 && b then .un .trunc .W32 (.var 25) else .var 25) ∧ (D b).S.reg r = some (.var 24)
  ro : ∀ p ∈ L.ro, p.1 < 50
  N : 26 ≤ L.N ∧ L.N ≤ 50
  wsN : ∀ p ∈ ws, 18 ≤ p.1 ∧ p.1 < L.N := by simp

end

public section

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem toNat_ofNat_of {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem ofNat_toNat (v : BitVec 64) : BitVec.ofNat 64 v.toNat = v := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A walk's leaves, each by its check.** -/
theorem leafAt_spec {lv : Option (List Leaf)} {ok : Leaf → Bool} (h : leafAt lv ok = true) : ∃ l, lv = some l ∧ ∀ lf ∈ l, ok lf = true := by
  unfold leafAt at h
  split at h
  · exact ⟨_, rfl, List.all_eq_true.mp h⟩
  · cases h

theorem allOf_of {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (List.mem_cons_self ..), allOf_of fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

theorem conds_mem [Kraken.Labels] {env : Env} : ∀ {cs : List (SBool × Bool)}, CondsOk env cs → ∀ {c : SBool} {b : Bool}, cs.contains (c, b) = true →
    c.eval env = b
  | [], _, c, b, hc => by simp at hc
  | (c', b') :: cs, h, c, b, hc => by
    rw [List.contains_cons, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (beq_iff_eq.mp hc)
      exact h.1
    · exact conds_mem h.2 hc

/-! ## Ghosts and words -/

section
variable [Kraken.Labels] {env : Env} {σ : List (Nat × Sym)} {j : Nat}

theorem gOf_some {s : Sym} (h : σ.lookup j = some s) : gOf σ env j = s.eval env := by unfold gOf sv; rw [h]; rfl

theorem gOf_none (h : σ.lookup j = none) : gOf σ env j = env.vars j := by unfold gOf sv; rw [h]; rfl

/-- A region's alignment, as a cut's bound says it. -/
theorem align_eval {r e : Nat} (he : e < 64) (h : (env.base r).toNat % 2 ^ e = 0) :
    ((alignFact r (2 ^ e)).1.eval env).toNat < (alignFact r (2 ^ e)).2 := by
  have hp : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) he
  show (BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 0) (BitVec.ofNat 64 (2 ^ e - 1))).toNat < 1
  rw [and64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod, h]
  exact Nat.one_pos

theorem ev_ptr {r o : Nat} : (Sym.ptr r (o : Int)).eval env = env.base r + BitVec.ofNat 64 o := by
  show env.base r + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast]

/-- The words that memory holds, as `enter` takes them. -/
theorem words_ok {d : DataMem} {ws : List Write} (h : ∀ w ∈ ws, w.n = 8 ∧ WordAt d (env.base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval env).toNat) :
    ∀ w ∈ ws, ∀ i < w.n, d.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := fun w hw i hi ↦ by
  obtain ⟨h8, hW⟩ := h w hw
  rw [← add_ofNat_add]
  exact byte_of_word hW rfl (by omega)

end

/-- A word in memory is below `2^64`. -/
theorem word_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]; exact wordOf_lt_pow d a 8

/-- The stores of a leaf: word `s` of region `r` is `f s`, for `s < n`. -/
@[expose] def storesOk (r n : Nat) (f : Nat → Sym) (S : SState) : Bool :=
  (List.range n).all fun s ↦ (List.range 8).all fun o ↦ findWrite r (8 * s + o) S.mem == some (f s, o)

theorem stores_get [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r n : Nat} {f : Nat → Sym} (h : storesOk r n f S = true)
    {b : BitVec 64} {N : Nat} (hr : env.regions[r]? = some (b, N)) (hN : 8 * n ≤ N) {s o : Nat} (hs : s < n) (ho : o < 8) :
    m.dmem.get? (b + BitVec.ofNat 64 (8 * s + o)) = some (byteOf ((f s).eval env) o) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h s (List.mem_range.mpr hs)) o (List.mem_range.mpr ho)
  rw [hm.mem r b N hr _ (by omega), memByte, beq_iff_eq.mp h1]

/-- **Bytes that a claim reads**, within a range of such. -/
theorem rdReg_sub {x : Ctx} {b : BitVec 64} {N o n : Nat} (hN : NoWrap b N) (ho : o + n ≤ N) (hn : 0 < n) (h : ∀ q, InRange b N q → x.J.Reads q) :
    RdReg x (b + BitVec.ofNat 64 o) n := by
  have hN' := hN
  unfold NoWrap at hN'
  have e : (b + BitVec.ofNat 64 o).toNat = b.toNat + o ∨ b.toNat + o = 2 ^ 64 := by
    rcases Nat.lt_or_ge (b.toNat + o) (2 ^ 64) with h | h
    · left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · right; omega
  refine ⟨by unfold NoWrap; omega, hn, fun i hi ↦ h _ ?_⟩
  rw [add_ofNat_add, InRange, toNat_add_ofNat_sub b (by omega)]
  omega

theorem rdReg_of {x : Ctx} {b : BitVec 64} {n : Nat} (hN : NoWrap b n) (hn : 0 < n) (h : ∀ q, InRange b n q → x.J.Reads q) : RdReg x b n := by
  have := rdReg_sub (o := 0) hN (by omega) hn h
  rwa [BitVec.add_zero] at this

/-! ## Mapped bytes -/

/-- The bytes of an array of words. -/
theorem ks_length (xs : List LeanVM.Parameters.K) : (xs.flatMap LeanVM.Parameters.K.toBytes).length = 8 * xs.length := by
  simp [List.length_flatMap, length_kBytes, Nat.mul_comm]

/-- An array of words whose bytes did not change. -/
theorem ks_agree {d d' : DataMem} {a : BitVec 64} {xs : List LeanVM.Parameters.K} (hr : ∀ p, InRange a (8 * xs.length) p → d'.get? p = d.get? p) (h : KsAt d a xs) :
    KsAt d' a xs := by
  have hN := h.1
  simp only [NoWrap] at hN
  refine ⟨h.1, fun i hi ↦ ?_⟩
  have hl := ks_length xs
  rw [hr _ (by rw [InRange, toNat_add_ofNat_sub a (by omega)]; omega)]; exact h.2 i hi

/-- A byte of a word. -/
theorem mapped_word {d : DataMem} {a q : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hq : InRange a 8 q) : (d.get? q).isSome := by
  have := h.1 _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

theorem mapped_bytes {d : DataMem} {a q : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (hq : InRange a bs.length q) : (d.get? q).isSome := by
  have := h _ hq
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  rw [this]; rfl

/-- `n` words from `a + o`. -/
@[expose] def WordsAt (d : DataMem) (a : BitVec 64) (o : Nat) : Nat → Prop
  | 0 => True
  | n + 1 => (∃ v, WordAt d (a + BitVec.ofNat 64 o) 8 v) ∧ WordsAt d a (o + 8) n

theorem WordsAt.mapped {d : DataMem} {a q : BitVec 64} : ∀ {n o : Nat}, WordsAt d a o n → o ≤ (q - a).toNat → (q - a).toNat < o + 8 * n → (d.get? q).isSome
  | 0, _, _, h1, h2 => by omega
  | n + 1, o, ⟨⟨_, h⟩, hs⟩, h1, h2 => by
    by_cases h8 : (q - a).toNat < o + 8
    · refine mapped_word h ?_
      have := (q - a).isLt
      rw [InRange, show (q - (a + BitVec.ofNat 64 o)).toNat = (q - a).toNat - o by bv_omega]
      omega
    · exact hs.mapped (by omega) (by omega)

/-- **A range of words is mapped**, the first at `a` itself. -/
theorem mapped_words {d : DataMem} {a q : BitVec 64} {n v : Nat} (h : WordAt d a 8 v) (hs : WordsAt d a 8 n) (hq : InRange a (8 * (n + 1)) q) :
    (d.get? q).isSome :=
  WordsAt.mapped (n := n + 1) (o := 0) ⟨⟨v, by rw [BitVec.add_zero]; exact h⟩, hs⟩ (Nat.zero_le _) (by rw [InRange] at hq; omega)

/-- The chain's bytes are mapped. -/
theorem chain_mapped {J : ChunkJob} {d : DataMem} {q : BitVec 64} (h : J.ChunkInv d) (hq : J.Chain q) : (d.get? q).isSome := by
  rcases hq with hq | hq | hq
  · exact mapped_word h.data hq
  · exact mapped_words (n := 1) h.cl ⟨⟨_, h.view⟩, trivial⟩ hq
  · exact mapped_words (n := 2) h.base ⟨⟨_, h.widthAt⟩, ⟨_, h.len⟩, trivial⟩ hq

/-! ## The count of chunks -/

theorem ceil_eq {n w : Nat} (hw : 0 < w) : (n + w - 1) / w = n / w + (if n % w = 0 then 0 else 1) := by
  have h := Nat.div_add_mod n w
  have hm := Nat.mod_lt n hw
  split
  · rename_i h0
    rw [show n + w - 1 = w * (n / w) + (w - 1) by omega, Nat.mul_add_div hw, Nat.div_eq_of_lt (show w - 1 < w by omega)]
  · rw [show n + w - 1 = w * (n / w + 1) + (n % w - 1) by rw [Nat.mul_succ]; omega, Nat.mul_add_div hw,
      Nat.div_eq_of_lt (show n % w - 1 < w by omega)]

/-- **A chunk's place**: it starts inside the buffer, and its length is the code's `min (n - w t) w`. -/
theorem lo_facts {J : ChunkJob} {t : Nat} (hw : 0 < J.w) (ht : t < (J.n + J.w - 1) / J.w) :
    J.w * t < J.n ∧ J.lo t = J.w * t ∧ J.lo (t + 1) = J.w * t + min (J.n - J.w * t) J.w ∧ J.lo (t + 1) ≤ J.n := by
  have h1 : J.w * t < J.n := by
    have h2 : J.w * (t + 1) ≤ J.n + J.w - 1 := by
      have := (Nat.le_div_iff_mul_le hw).mp (show t + 1 ≤ _ from ht)
      rwa [Nat.mul_comm] at this
    rw [Nat.mul_succ] at h2
    omega
  refine ⟨h1, Nat.min_eq_right (Nat.le_of_lt h1), ?_, Nat.min_le_left _ _⟩
  unfold ChunkJob.lo
  rw [Nat.mul_succ]
  omega

theorem cnt_eval [Kraken.Labels] {env : Env} {n w : Nat} (hw : 0 < w) (hw' : w < 2 ^ 64)
    (h60 : env.vars 60 = BitVec.ofNat 64 (n / w)) (h61 : env.vars 61 = BitVec.ofNat 64 (n % w)) :
    cntS.eval env = BitVec.ofNat 64 ((n + w - 1) / w) := by
  have hr := Nat.mod_lt n hw
  have e0 : ∀ q : BitVec 64, q - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = q := fun q ↦ by bv_omega
  have e1 : ∀ q : BitVec 64, q - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 0 = q + BitVec.ofNat 64 1 := fun q ↦ by bv_omega
  rw [ceil_eq hw]
  simp only [cntS, Sym.eval, ev_ult, sub64, h60, h61, toNat_ofNat_of (show n % w < 2 ^ 64 by omega), toNat_ofNat_of (show 1 < 2 ^ 64 by decide)]
  by_cases h0 : n % w = 0
  · simp only [h0, show decide (0 < 1) = true from rfl, ite_true, Nat.add_zero]; exact e0 _
  · simp only [show decide (n % w < 1) = false from decide_eq_false (by omega), h0, ite_false, Bool.false_eq_true, BitVec.ofNat_add]; exact e1 _

theorem wtS_eval [Kraken.Labels] {env : Env} {w t : Nat} (e24 : env.vars 24 = BitVec.ofNat 64 w) (e50 : env.vars 50 = BitVec.ofNat 64 t) :
    wtS.eval env = BitVec.ofNat 64 (w * t) := by
  show BinOp.apply .mul .W64 (env.vars 24) (env.vars 50) = _
  rw [mul64, e24, e50, ← BitVec.ofNat_mul]

theorem lenS_eval [Kraken.Labels] {env : Env} {w n t : Nat} (e24 : env.vars 24 = BitVec.ofNat 64 w) (e25 : env.vars 25 = BitVec.ofNat 64 n)
    (e50 : env.vars 50 = BitVec.ofNat 64 t) (hw : w < 2 ^ 64) (hn : n < 2 ^ 64) (ht : w * t ≤ n) : lenS.eval env = BitVec.ofNat 64 (min (n - w * t) w) := by
  have er : restS.eval env = BitVec.ofNat 64 (n - w * t) := by
    show BinOp.apply .sub .W64 (env.vars 25) (wtS.eval env) = _
    rw [sub64, e25, wtS_eval e24 e50]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_sub (by rw [toNat_ofNat_of hn]; exact ht), toNat_ofNat_of hn, toNat_ofNat_of (by omega)]
  have e1 : (SBool.cmp .ult .W64 restS (.var 24)).eval env = decide (n - w * t < w) := by
    rw [ev_ult, er, show (Sym.var 24).eval env = _ from e24, toNat_ofNat_of (by omega), toNat_ofNat_of hw]
  show (if (!(SBool.cmp .ult .W64 restS (.var 24)).eval env) = true then env.vars 24 else restS.eval env) = _
  rw [e1, e24, er]
  by_cases h : n - w * t < w
  · rw [decide_eq_true h, ite_eq_right (by decide), Nat.min_eq_left (by omega)]
  · rw [decide_eq_false h, ite_eq_left (by decide), Nat.min_eq_right (by omega)]

/-- The count is a word. -/
theorem cnt_lt {n w : Nat} (hw : 0 < w) (hn : n < 2 ^ 64) : (n + w - 1) / w < 2 ^ 64 := by
  rw [ceil_eq hw]
  have h := Nat.div_add_mod n w
  have := Nat.div_le_self n w
  split
  · omega
  · rcases (by omega : w = 1 ∨ 2 ≤ w) with rfl | h2
    · omega
    · have : n / w ≤ n / 2 := Nat.div_le_div_left h2 (by decide)
      omega

section
variable [Host] {x : Ctx} {L : Lay} {k : Nat} {G : Nat → BitVec 64} {dT : DataMem} {a b : Nat} {Q : (Nat → BitVec 64) → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {tr : MachineState → (MachineState → Prop) → Prop} {code : List Directive} {ws : List (Nat × Nat)} {cut32 : Bool}

/-- **A division** of the ghost `iN` by the ghost `iD`, in 64 or 32 bits, from the cut `A` to the cut `B` just after it: the quotient is the ghost `60`, the remainder the
ghost `61`, and what is known must not speak of these two. -/
theorem divStepG {A B : Cut2} (hp : Placed code k) (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (h : Ok L.F x) (hC : ConOk x L G)
    (hsA : ShapeL L [] ws A) (hsB : ShapeL L [] ws B) (hws : StOwn L.F x ws g) (hwN : ∀ p ∈ ws, p.1 < 60) (hro : ∀ p ∈ L.ro, p.1 < 50) (hLN : L.N ≤ 50)
    (hBa : B.aliases = []) (hBb : B.bounds = [])
    (hi : B.i = A.i + 1) {r : Reg64} {iN iD N D : Nat} (hiN : iN ≠ 60 ∧ iN ≠ 61) (hiD : iD ≠ 60 ∧ iD ≠ 61) {b32 : Bool}
    (hdiv : code[A.i]? = some (divDir (if b32 then .W32 else .W64) r) ∧ edgeB L [] A B (afterDiv 60 61 A.S) = true ∧
      stFree (some 60) A.S = true ∧ stFree (some 61) A.S = true ∧ A.S.reg .rdx = some (.lit 0) ∧
      (A.S.reg .rax = some (if b32 then .un .trunc .W32 (.var iN) else .var iN) ∨ A.S.reg .rax = some (.var iN)) ∧ A.S.reg r = some (.var iD))
    (hD : 0 < D) (hD' : D < 2 ^ 64) (hN : N < 2 ^ 64) (h32 : b32 = true → D < 2 ^ 32 ∧ N < 2 ^ 32)
    (Qset : ∀ g j v, j = 60 ∨ j = 61 → Q g → Q (setG g j v)) (gN : g iN = BitVec.ofNat 64 N) (gD : g iD = BitVec.ofNat 64 D)
    (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G dT a b fun g ↦ Q g ∧
      g 60 = BitVec.ofNat 64 (N / D) ∧ g 61 = BitVec.ofNat 64 (N % D)) g' st') st := by
  obtain ⟨hd, hok, f60, f61, rdx, rax, rr⟩ := hdiv
  have hrs : ∀ j, 60 ≤ j → ∀ p ∈ A.rs, p.1 ≠ j := fun j hj p hp ↦ by
    rw [hsA.rs] at hp
    simp only [List.append_nil, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · simp only; omega
    · have := hro p hp; omega
    · have := hwN p hp; omega
  have hset : ∀ {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {v : BitVec 64}, 60 ≤ j → (j = 60 ∨ j = 61) → PB x L.N G dT a b Q g d →
      PB x L.N G dT a b Q (setG g j v) d := fun {g d j v} hj hj' hP ↦
    { hP with con := fun i h1 h2 ↦ (setG_ne (by omega)).trans (hP.con i h1 h2), q := Qset _ _ _ hj' hP.q }
  have h1 := hA.update (P := PB x L.N G dT a b Q) (j := 60) (x := BitVec.ofNat 64 (N / D)) (by decide) (hrs 60 (by decide)) f60 (fun _ ↦ Iff.rfl)
    (hset (by decide) (.inl rfl) hA.p)
  have h2 := h1.update (P := PB x L.N G dT a b Q) (j := 61) (x := BitVec.ofNat 64 (N % D)) (by decide) (hrs 61 (by decide)) f61 (fun _ ↦ Iff.rfl)
    (hset (by decide) (.inr rfl) h1.p)
  have g60 : setG (setG g 60 (BitVec.ofNat 64 (N / D))) 61 (BitVec.ofNat 64 (N % D)) 60 = BitVec.ofNat 64 (N / D) :=
    (setG_ne (show (60 : Nat) ≠ 61 by decide)).trans setG_eq
  have g61 : setG (setG g 60 (BitVec.ofNat 64 (N / D))) 61 (BitVec.ofNat 64 (N % D)) 61 = BitVec.ofNat 64 (N % D) := setG_eq
  have keep : ∀ j, j ≠ 60 ∧ j ≠ 61 → setG (setG g 60 (BitVec.ofNat 64 (N / D))) 61 (BitVec.ofNat 64 (N % D)) j = g j := fun j hj ↦
    (setG_ne hj.2).trans (setG_ne hj.1)
  have e24 := (keep iD hiD).trans gD
  have e25 := (keep iN hiN).trans gN
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + A.i) := hA.pc
  subst hpc
  have vr : d.regs.get64 r = BitVec.ofNat 64 D := (h2.m.regs _ _ rr).trans e24
  have vx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := h2.m.regs _ _ rdx
  have vlo : ∀ v : Nat, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv ↦ by
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have vlow : (low (if b32 then .W32 else .W64) (d.regs.get64 r)).toNat = D := by
    rw [vr]
    cases b32 with
    | true => exact vlo _ (h32 rfl).1
    | false => rw [ite_eq_right (by decide), low_W64]; exact toNat_ofNat_of hD'
  have vax : (low (if b32 then .W32 else .W64) (d.regs.get64 .rax)).toNat = N := by
    have hv : d.regs.get64 .rax = BitVec.ofNat 64 N → (low (if b32 then .W32 else .W64) (d.regs.get64 .rax)).toNat = N := fun e ↦ by
      rw [e]
      cases b32 with
      | true => exact vlo _ (h32 rfl).2
      | false => rw [ite_eq_right (by decide), low_W64]; exact toNat_ofNat_of hN
    rcases rax with rax | rax
    · cases b32 with
      | true =>
        rw [h2.m.regs _ _ rax]
        show (low .W32 (UnOp.apply .trunc .W32 (setG _ _ _ iN))).toNat = _
        rw [e25]
        have := (h32 rfl).2
        simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      | false => exact hv ((h2.m.regs _ _ rax).trans e25)
    · exact hv ((h2.m.regs _ _ rax).trans e25)
  refine Eventually.thenR hl (step_divAcc (i := 60) (j := 61) (w := if b32 then .W32 else .W64) (by cases b32 <;> simp) (placed_infix hp hd) h2.m
    (by rw [vx]; cases b32 <;> rfl) (fun e ↦ by rw [e] at vlow; rw [← vlow] at hD; cases b32 <;> exact absurd hD (by decide)) ?_ ?_) fun st1 ⟨hpc1, hm1⟩ ↦ ?_
  · rw [udivW, vax, vlow]; exact g60
  · rw [umodW, vax, vlow]; exact g61
  · have hw2 := hws.congr fun p hp ↦ keep p.1 (by have := hwN p hp; omega)
    have hB := stepS (rx := []) (Q' := fun g ↦ Q g ∧ g 60 = BitVec.ofNat 64 (N / D) ∧ g 61 = BitVec.ofNat 64 (N % D)) (M := fun _ _ ↦ True) h hC h2 h2.p
      hsA hsB hm1 (by rw [hpc1, hi, Nat.add_assoc]) (edgeS_of hok) hw2.1 (by simp) hw2.own (by simp [hBa]) (by simp [hBb]) ⟨h2.p.q, g60, g61⟩ trivial
    exact .done _ ⟨_, forget hB hB.p.1⟩

/-- **A division** of the ghost `iN` by the ghost `iD`, both below `60`, in 64 or 32 bits, from the cut `A` to the cut `B` just after it. -/
theorem divStepL {A B : Cut2} (hp : Placed code k) (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (h : Ok L.F x) (hC : ConOk x L G)
    (hsA : ShapeL L [] ws A) (hsB : ShapeL L [] ws B) (hws : StOwn L.F x ws g) (hwN : ∀ p ∈ ws, p.1 < 60) (hro : ∀ p ∈ L.ro, p.1 < 50) (hLN : L.N ≤ 50)
    (hBa : B.aliases = []) (hBb : B.bounds = [])
    (hi : B.i = A.i + 1) {r : Reg64} {iN iD N D : Nat} (hiN : iN < 60) (hiD : iD < 60) {b32 : Bool}
    (hdiv : code[A.i]? = some (divDir (if b32 then .W32 else .W64) r) ∧ edgeB L [] A B (afterDiv 60 61 A.S) = true ∧
      stFree (some 60) A.S = true ∧ stFree (some 61) A.S = true ∧ A.S.reg .rdx = some (.lit 0) ∧
      (A.S.reg .rax = some (if b32 then .un .trunc .W32 (.var iN) else .var iN) ∨ A.S.reg .rax = some (.var iN)) ∧ A.S.reg r = some (.var iD))
    (hD : 0 < D) (hD' : D < 2 ^ 64) (hN : N < 2 ^ 64) (h32 : b32 = true → D < 2 ^ 32 ∧ N < 2 ^ 32)
    (Qset : ∀ g j v, 60 ≤ j → Q g → Q (setG g j v)) (gN : g iN = BitVec.ofNat 64 N) (gD : g iD = BitVec.ofNat 64 D)
    (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G dT a b fun g ↦ Q g ∧
      g 60 = BitVec.ofNat 64 (N / D) ∧ g 61 = BitVec.ofNat 64 (N % D)) g' st') st := 
  divStepG hp hl h hC hsA hsB hws hwN hro hLN hBa hBb hi (by omega) (by omega) hdiv hD hD' hN h32 (fun g j v hj ↦ Qset g j v (by omega)) gN gD hA

/-- The same between cuts without other regions. -/
theorem divStep {A B : Cut2} (hp : Placed code k) (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (h : Ok L.F x) (hC : ConOk x L G)
    (hsA : Shape L [] none A) (hsB : Shape L [] none B) (hro : ∀ p ∈ L.ro, p.1 < 50) (hLN : L.N ≤ 50) (hBa : B.aliases = []) (hBb : B.bounds = [])
    (hi : B.i = A.i + 1) {r : Reg64} {iN iD N D : Nat} (hiN : iN < 60) (hiD : iD < 60) {b32 : Bool}
    (hdiv : code[A.i]? = some (divDir (if b32 then .W32 else .W64) r) ∧ edgeB L [] A B (afterDiv 60 61 A.S) = true ∧
      stFree (some 60) A.S = true ∧ stFree (some 61) A.S = true ∧ A.S.reg .rdx = some (.lit 0) ∧
      (A.S.reg .rax = some (if b32 then .un .trunc .W32 (.var iN) else .var iN) ∨ A.S.reg .rax = some (.var iN)) ∧ A.S.reg r = some (.var iD))
    (hD : 0 < D) (hD' : D < 2 ^ 64) (hN : N < 2 ^ 64) (h32 : b32 = true → D < 2 ^ 32 ∧ N < 2 ^ 32)
    (Qset : ∀ g j v, 60 ≤ j → Q g → Q (setG g j v)) (gN : g iN = BitVec.ofNat 64 N) (gD : g iD = BitVec.ofNat 64 D)
    (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G dT a b fun g ↦ Q g ∧
      g 60 = BitVec.ofNat 64 (N / D) ∧ g 61 = BitVec.ofNat 64 (N % D)) g' st') st :=
  divStepL (ws := []) hp hl h hC hsA hsB ⟨by simp, by simp⟩ (by simp) hro hLN hBa hBb hi hiN hiD hdiv hD hD' hN h32 Qset gN gD hA

/-- **The division** of the length by the width. -/
theorem BoundsCode.divide (C : BoundsCode L code ws cut32) (hws : StOwn L.F x ws G) (hp : Placed code k) (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (h : Ok L.F x)
    (hC : ConOk x L G) (hw : 0 < x.J.w) (hw' : x.J.w < 2 ^ 64) (hn : x.J.n < 2 ^ 64) (g24 : G 24 = BitVec.ofNat 64 x.J.w) (g25 : G 25 = BitVec.ofNat 64 x.J.n)
    (Qset : ∀ g j v, 60 ≤ j → Q g → Q (setG g j v)) {b32 : Bool} (h32 : b32 = true → x.J.w < 2 ^ 32 ∧ x.J.n < 2 ^ 32)
    (hA : At2 k x.m0 L.F (x.Out L.F) noH (C.D b32) (PB x L.N G dT a b Q) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 L.F (x.Out L.F) noH (C.Q b32) (PB x L.N G dT a b fun g ↦ Q g ∧
      g 60 = BitVec.ofNat 64 (x.J.n / x.J.w) ∧ g 61 = BitVec.ofNat 64 (x.J.n % x.J.w)) g' st') st := by
  have hN := C.N
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := C.div b32
  exact divStepL hp hl h hC (C.sD b32) (C.sQ b32) (hws.congr fun p hp ↦ hA.p.con _ (C.wsN p hp).1 (C.wsN p hp).2)
    (fun p hp ↦ by have := C.wsN p hp; omega) C.ro hN.2 (C.free b32).2.2.1 (C.free b32).2.2.2.1 (C.free b32).2.2.2.2 (by decide) (by decide) ⟨d1, d2, d3, d4, d5, by
      cases cut32
      · exact .inr d6
      · exact .inl d6, d7⟩ hw hw' hn
    h32 Qset ((hA.p.con 25 (by decide) (by omega)).trans g25) ((hA.p.con 24 (by decide) (by omega)).trans g24) hA

/-- **From a chunk's start to its bounds**: the count is not zero and the chunk is below it. -/
theorem BoundsCode.boundsL (C : BoundsCode L code ws cut32) (hws : StOwn L.F x ws G) (hp : Placed code k) (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (h : Ok L.F x)
    (hC : ConOk x L G) (hw : 0 < x.J.w) (hw' : x.J.w < 2 ^ 64) (hn : x.J.n < 2 ^ 64) (g24 : G 24 = BitVec.ofNat 64 x.J.w) (g25 : G 25 = BitVec.ofNat 64 x.J.n)
    (Qset : ∀ g j v, 60 ≤ j → Q g → Q (setG g j v)) {t : Nat} (ht : t < (x.J.n + x.J.w - 1) / x.J.w) (Qt : ∀ g, Q g → g 50 = BitVec.ofNat 64 t)
    (hA : At2 k x.m0 L.F (x.Out L.F) noH C.H (PB x L.N G dT a b Q) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 L.F (x.Out L.F) noH C.C (PB x L.N G dT a b Q) g' st') st := by
  have hN := C.N
  have own : ∀ {A : Cut2} {P : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState},
      At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b P) g st → StOwn L.F x ws g := fun hA ↦
    hws.congr fun p hp ↦ hA.p.con _ (C.wsN p hp).1 (C.wsN p hp).2
  have low : ∀ {A : Cut2} {P : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState},
      At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b P) g st → Own L.F x ws (gOf [] (A.envAt k g st.data)) := fun hA ↦ (own hA).own
  have e24 := (hA.p.con 24 (by decide) (by omega)).trans g24
  have e25 := (hA.p.con 25 (by decide) (by omega)).trans g25
  -- the division and the test of the chunk
  have rest : ∀ b32 g1 st1, (b32 = true → x.J.w < 2 ^ 32 ∧ x.J.n < 2 ^ 32) →
      At2 k x.m0 L.F (x.Out L.F) noH (C.D b32) (PB x L.N G dT a b Q) g1 st1 →
      Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 L.F (x.Out L.F) noH C.C (PB x L.N G dT a b Q) g' st') st1 := fun b32 g1 st1 h32 hD ↦ by
    refine Eventually.bindR (C.divide hws hp hl h hC hw hw' hn g24 g25 Qset h32 hD) fun st2 ⟨g2, hQ⟩ ↦ ?_
    obtain ⟨q1, q2, q3⟩ := hQ.p.q
    have hcnt : cntS.eval ((C.Q b32).envAt k g2 st2.data) = BitVec.ofNat 64 ((x.J.n + x.J.w - 1) / x.J.w) := cnt_eval hw hw' q2 q3
    have hlt : (SBool.cmp .ult .W64 (.var 50) cntS).eval ((C.Q b32).envAt k g2 st2.data) = true := by
      have ht' := cnt_lt hw hn
      rw [ev_ult, hcnt, show Sym.eval _ (.var 50) = BitVec.ofNat 64 t from Qt _ q1, toNat_ofNat_of (by omega), toNat_ofNat_of ht']
      exact decide_eq_true ht
    obtain ⟨lv, hrun, hlv⟩ := leafAt_spec (C.wQ b32)
    refine walkL hl hp h hC (C.sQ b32) hQ hQ.p (by simp) (own hQ).own hrun (allOf_of fun lf hlf ↦ ?_) (allOf_of fun lf hlf st' ⟨hm, hc, hpc⟩ ↦ ?_)
    · have := hlv lf hlf; revert this; cases lf.stop <;> simp [Stop.RetOk]
    · have := hlv lf hlf
      revert this hpc
      cases lf.stop with
      | «at» i =>
        intro hpc hk
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
        rcases hk with (hk | hk) | ⟨hi, hk⟩
        · exact absurd ((conds_mem hc hk).symm.trans hlt) (by decide)
        · have := conds_mem hc hk
          rw [SBool.eval, hlt] at this
          cases this
        · subst hi
          have hB := stepS (Q' := Q) (M := fun _ _ ↦ True) h hC hQ hQ.p (C.sQ b32) C.sC hm hpc hk (own hQ).1 (by simp) (low hQ) (by simp [C.freeC.1])
            (by simp [C.freeC.2]) q1 trivial
          exact .done _ ⟨_, forget hB hB.p.1⟩
      | _ => intro _ hk; cases hk
  obtain ⟨lv, hrun, hlv⟩ := leafAt_spec C.wH
  have hz : wZero.eval (C.H.envAt k g st.data) = false := by
    rw [wZero, ev_eq]
    refine decide_eq_false fun e ↦ ?_
    have e : BinOp.apply .and .W64 (g 24) (g 24) = BitVec.ofNat 64 0 := e
    rw [and64, BitVec.and_self, e24] at e
    have := ofNat_inj hw' (by decide) e
    omega
  refine walkL hl hp h hC C.sH hA hA.p (by simp) (own hA).own hrun (allOf_of fun lf hlf ↦ ?_) (allOf_of fun lf hlf st' ⟨hm, hc, hpc⟩ ↦ ?_)
  · have := hlv lf hlf; revert this; cases lf.stop <;> simp [Stop.RetOk]
  · have := hlv lf hlf
    revert this hpc
    cases lf.stop with
    | «at» i =>
      intro hpc hk
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
      rcases hk with (hk | ⟨⟨hk1, hi⟩, hk⟩) | ⟨⟨hk1, hi⟩, hk⟩
      · exact absurd ((conds_mem hc hk).symm.trans hz) (by decide)
      · subst hi
        have hB := stepS (Q' := Q) (M := fun _ _ ↦ True) h hC hA hA.p C.sH (C.sD false) hm hpc hk (own hA).1 (by simp) (low hA)
          (by simp [(C.free false).1]) (by simp [(C.free false).2.1]) hA.p.q trivial
        exact rest false _ _ (fun e ↦ by cases e) (forget hB hB.p.1)
      · subst hi
        have hB := stepS (Q' := Q) (M := fun _ _ ↦ True) h hC hA hA.p C.sH (C.sD true) hm hpc hk (own hA).1 (by simp) (low hA)
          (by simp [(C.free true).1]) (by simp [(C.free true).2.1]) hA.p.q trivial
        refine rest true _ _ (fun _ ↦ ?_) (forget hB hB.p.1)
        have hh := conds_mem hc hk1
        rw [hZero, ev_eq] at hh
        have e : BinOp.apply .shr .W64 (BinOp.apply .or .W64 (g 25) (g 24)) (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 := of_decide_eq_true hh
        rw [or64, shr64 _ (by decide), e24, e25] at e
        have e := congrArg BitVec.toNat e
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, toNat_ofNat_of hw', toNat_ofNat_of hn, Nat.shiftRight_eq_div_pow] at e
        have h1 : x.J.n ≤ x.J.n ||| x.J.w := Nat.left_le_or
        have h2 : x.J.w ≤ x.J.n ||| x.J.w := Nat.right_le_or
        have e : (x.J.n ||| x.J.w) / 2 ^ 32 = 0 := e
        omega
    | _ => intro _ hk; cases hk

/-- The same for cuts without other regions. -/
theorem BoundsCode.bounds (C : BoundsCode L code) (hp : Placed code k) (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (h : Ok L.F x)
    (hC : ConOk x L G) (hw : 0 < x.J.w) (hw' : x.J.w < 2 ^ 64) (hn : x.J.n < 2 ^ 64) (g24 : G 24 = BitVec.ofNat 64 x.J.w) (g25 : G 25 = BitVec.ofNat 64 x.J.n)
    (Qset : ∀ g j v, 60 ≤ j → Q g → Q (setG g j v)) {t : Nat} (ht : t < (x.J.n + x.J.w - 1) / x.J.w) (Qt : ∀ g, Q g → g 50 = BitVec.ofNat 64 t)
    (hA : At2 k x.m0 L.F (x.Out L.F) noH C.H (PB x L.N G dT a b Q) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 L.F (x.Out L.F) noH C.C (PB x L.N G dT a b Q) g' st') st :=
  C.boundsL ⟨by simp, by simp⟩ hp hl h hC hw hw' hn g24 g25 Qset ht Qt hA

/-! ## A walk by its check -/

/-- A leaf whose check lets only cuts and returns pass is no call. -/
theorem retOk_of {ok : Leaf → Bool} (hs : ∀ lf, ok lf = true → (∃ i, lf.stop = .at i) ∨ ∃ a, lf.stop = .ret a) {lf : Leaf} (h : ok lf = true)
    (env : Env) (k : Nat) : lf.stop.RetOk env k := by
  rcases hs lf h with ⟨i, e⟩ | ⟨i, e⟩ <;> rw [e] <;> trivial

/-- **A walk from a cut, each leaf by its check.** -/
theorem walkAt (hp : Placed code k) (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (h : Ok L.F x) (hC : ConOk x L G) {A : Cut2}
    {rx : List (Nat × Nat)} {w : Option (Nat × Nat)} (hsA : Shape L rx w A) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G dT a b Q) g st)
    (hx : ∀ p ∈ rx, RdReg x (g p.1) p.2) (hw : ∀ p ∈ w, WrReg x (g p.1) p.2) {cuts : List Nat} {ok : Leaf → Bool}
    (hrun : leafAt (run code (jumpTable code) cuts A.i A.S) ok = true)
    (hs : ∀ lf, ok lf = true → (∃ i, lf.stop = .at i) ∨ ∃ a, lf.stop = .ret a) {R : MachineState → Prop}
    (cont : ∀ lf st', ok lf = true → Match (A.envAt k g st.data) lf.S st'.data → CondsOk (A.envAt k g st.data) lf.conds →
      lf.stop.Ok (A.envAt k g st.data) k st' → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨lv, hr, hlv⟩ := leafAt_spec hrun
  exact walk hl hp h hC hsA hA hx hw hr (allOf_of fun lf hlf ↦ retOk_of hs (hlv lf hlf) _ _)
    (allOf_of fun lf hlf st' ⟨hm, hc, hpc⟩ ↦ cont lf st' (hlv lf hlf) hm hc hpc)

/-! ## The loop over the chunks -/

/-- **A claim's loop**: the cut `A` at the head of a chunk, the cut `X` at the end of the loop, with `Q t` what is known at the head of chunk `t`. -/
structure Loop (x : Ctx) (L : Lay) (k : Nat) (tr : MachineState → (MachineState → Prop) → Prop) (G : Nat → BitVec 64) (A X : Cut2)
    (Q : Nat → (Nat → BitVec 64) → Prop) (QX : (Nat → BitVec 64) → Prop) : Prop where
  enter : Eventually tr (fun st ↦ ∃ g, At2 k x.m0 L.F (x.Out L.F) noH A
    (PB x L.N G x.m0.dmem (x.J.lo x.c.start) (x.J.lo x.c.start) (Q x.c.start)) g st) ⟨x.m0, Host.addrOf k⟩
  turn : ∀ t g st, x.c.start ≤ t → t < x.c.stop → At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G st.data.dmem (x.J.lo t) (x.J.lo t) (Q t)) g st →
    Eventually tr (fun st' ↦ ∃ g',
      (t + 1 < x.c.stop ∧ At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G st.data.dmem (x.J.lo t) (x.J.lo (t + 1)) (Q (t + 1))) g' st') ∨
      (t + 1 = x.c.stop ∧ At2 k x.m0 L.F (x.Out L.F) noH X (PB x L.N G st.data.dmem (x.J.lo t) (x.J.lo (t + 1)) QX) g' st')) st
  leave : ∀ g dT a b st, At2 k x.m0 L.F (x.Out L.F) noH X (PB x L.N G dT a b QX) g st →
    Eventually tr (fun st' ↦ st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) ∧ st'.data.df = false ∧ st'.data.dmem = st.data.dmem) st

/-- **The contract of a job from its loop**, whose words `G` may hang on the claim's entry. -/
theorem chunksRun_at {rt : Runtime} {J : ChunkJob} {S T : Nat} {vt cell : BitVec 64} {Stp : MachineState → Prop} (ok : J.Ok) (hF : L.F ≤ S)
    (mapped : ∀ d, J.ChunkInv d → ∀ q, J.Reads q → (d.get? q).isSome) {A X : Cut2} {Q : Nat → (Nat → BitVec 64) → Prop} {QX : (Nat → BitVec 64) → Prop}
    {G : MachineData → Nat → BitVec 64}
    (run : ∀ c m, Ok L.F ⟨J, c, m, S⟩ → ∀ tr, (∀ s P, step1Acc (Ctx.Rd ⟨J, c, m, S⟩) (Ctx.Wr ⟨J, c, m, S⟩) Host.exe s P → tr s P) →
      (∀ s P, MemCallIn rt.loose (Ctx.Rd ⟨J, c, m, S⟩) (Ctx.Wr ⟨J, c, m, S⟩) s P → tr s P) → Loop ⟨J, c, m, S⟩ L k tr (G m) A X Q QX) :
    J.ChunksRun rt S T vt cell (Host.addrOf k) Stp := by
  refine ChunkJob.ChunksRun.of_turns ok fun c m hc hpre _ ↦ ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -, h10⟩ := hpre
  have h : Ok L.F ⟨J, c, m, S⟩ := ⟨hc.1, hc.2.1, h1, h2, h3, h4, hF, ⟨h5, h10⟩, h6, h8, ok, mapped⟩
  have l := run c m h (RunStepIn Host.exe rt.loose (Ctx.Rd ⟨J, c, m, S⟩) (Ctx.Wr ⟨J, c, m, S⟩)) (fun s P hs ↦ .inl (step1Acc_iff.mp hs)) fun s P hs ↦ .inr hs
  refine ⟨⟨fun t st ↦ ∃ g dT a b, (t < c.stop ∧ b = J.lo t ∧ At2 k m L.F (Ctx.Out L.F ⟨J, c, m, S⟩) noH A (PB ⟨J, c, m, S⟩ L.N (G m) dT a b (Q t)) g st) ∨
    (t = c.stop ∧ At2 k m L.F (Ctx.Out L.F ⟨J, c, m, S⟩) noH X (PB ⟨J, c, m, S⟩ L.N (G m) dT a b QX) g st), ?_, fun t st hst ht hA _ ↦ ?_, fun st hA ↦ ?_⟩⟩
  · exact l.enter.monoR fun st ⟨g, hg⟩ ↦ ⟨⟨g, _, _, _, .inl ⟨hc.1, rfl, hg⟩⟩, hg.p.grown⟩
  · obtain ⟨g, dT, a, b, ⟨-, rfl, hA⟩ | ⟨rfl, -⟩⟩ := hA
    · refine (l.turn t g st hst ht (rebase hA _ (J.lo_le t))).monoR fun st' ⟨g', hg⟩ ↦ ?_
      rcases hg with ⟨h1, hg⟩ | ⟨h1, hg⟩
      · exact ⟨⟨g', _, _, _, .inl ⟨h1, rfl, hg⟩⟩, hg.p.grown⟩
      · exact ⟨⟨g', _, _, _, .inr ⟨h1, hg⟩⟩, hg.p.grown⟩
    · omega
  · obtain ⟨g, dT, a, b, ⟨h1, -⟩ | ⟨-, hA⟩⟩ := hA
    · exact absurd h1 (Nat.lt_irrefl _)
    · exact l.leave g dT a b st hA

/-- **The contract of a job from its loop.** -/
theorem chunksRun_of {rt : Runtime} {J : ChunkJob} {S T : Nat} {vt cell : BitVec 64} {Stp : MachineState → Prop} (ok : J.Ok) (hF : L.F ≤ S)
    (mapped : ∀ d, J.ChunkInv d → ∀ q, J.Reads q → (d.get? q).isSome) {A X : Cut2} {Q : Nat → (Nat → BitVec 64) → Prop} {QX : (Nat → BitVec 64) → Prop}
    (run : ∀ c m, Ok L.F ⟨J, c, m, S⟩ → ∀ tr, (∀ s P, step1Acc (Ctx.Rd ⟨J, c, m, S⟩) (Ctx.Wr ⟨J, c, m, S⟩) Host.exe s P → tr s P) →
      (∀ s P, MemCallIn rt.loose (Ctx.Rd ⟨J, c, m, S⟩) (Ctx.Wr ⟨J, c, m, S⟩) s P → tr s P) → Loop ⟨J, c, m, S⟩ L k tr G A X Q QX) :
    J.ChunksRun rt S T vt cell (Host.addrOf k) Stp :=
  chunksRun_at (G := fun _ ↦ G) ok hF mapped run

end

end

end ProverX64V3Clmul.Whir.ChunkWalk
