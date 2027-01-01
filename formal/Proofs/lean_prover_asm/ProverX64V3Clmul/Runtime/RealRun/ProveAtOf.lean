module

public import ProverX64V3Clmul.Runtime.RealRun.ProveAt
public import ProverX64V3Clmul.Runtime.RealRun.BuildPreOf
public import ProverX64V3Clmul.Runtime.RealRun.FromCommittedAtOf
public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaimOf
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy
import ProverAsm.Heavy

/-!
# The checks at the entry of `Witness::prove` give `ProvePre`

- `natR_of`, `f192R_of`, `vecR_of`: a word, a scalar, a `Vec` in the layouts of the statement, from the regions `rd` that have its bytes.
- `gkrWitnessAt_of`, `outputAt_of'`: the witness and the output claim.
- **`provePre_of`**: `proveParts` gives `Entry (proveCall R s rt S v)`, for a runtime whose invariant holds.

This module is not in the program `realrun`: its imports are proofs.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Statement (NatAt KAt F192At VecAt SliceAt ElemsAt at' leBytes)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.Mle.EqEval (EAt)

public section

variable {s : Stop} {rd : List (BitVec 64 × Nat)}

theorem inRd_of {a : BitVec 64} {n : Nat} (h : insideB a n rd = true) {i : Nat} (hi : i < n) : InRegions rd (a + BitVec.ofNat 64 i) := inside_of h (inRange_off hi)

theorem mapped_at {a : BitVec 64} {n o k : Nat} (h : Mapped s.data.dmem a n) (hk : o + k ≤ n) : Mapped s.data.dmem (a + BitVec.ofNat 64 o) k := fun i hi ↦ by
  have := h (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- A number of the statement with its bytes in the regions. -/
theorem natR {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {n v : Nat} (h : NatAt (fun _ ↦ True) d a n v) (hr : ∀ i < n, R (a + BitVec.ofNat 64 i)) : NatAt R d a n v :=
  ⟨h.1, h.2.1, fun i hi ↦ hr i (by simpa [leBytes] using hi)⟩

/-- The word at `a`, its bytes in the regions. -/
theorem natR_of {R : BitVec 64 → Prop} {a : BitVec 64} (hm : Mapped s.data.dmem a 8) (hf : fits s.dataRegions = true) (hr : ∀ i < 8, R (a + BitVec.ofNat 64 i)) :
    NatAt R s.data.dmem a 8 (wordVal s a 8) := natR (natAt_of_wordAt (wordAt_val hf hm) (Nat.lt_of_lt_of_eq (wordVal_lt hf a) (by norm_num))) hr

theorem wordR_of {a : BitVec 64} (h : wordRB s rd a = true) : NatAt (InRegions rd) s.data.dmem a 8 (wordVal s a 8) := by
  rw [wordRB, Bool.and_eq_true] at h
  exact natR_of (mappedAt_of h.1) (fits_of_mapped h.1) fun i hi ↦ inRd_of h.2 hi

theorem eAt_mapped {a : BitVec 64} (hf : fits s.dataRegions = true) (hm : Mapped s.data.dmem a 24) : EAt s.data.dmem a (f192Of s a).toE := by
  have w (o : Nat) (ho : o + 8 ≤ 24) : WordAt s.data.dmem (a + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 (wordVal s (a + BitVec.ofNat 64 o) 8)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordVal_lt hf _)]
    exact wordAt_val hf (mapped_at hm ho)
  have h0 := w 0 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h0
  exact ⟨h0, w 8 (by decide), w 16 (by decide)⟩

/-- The scalar at `a`, its bytes in `R`. -/
theorem f192R_of {R : BitVec 64 → Prop} {a : BitVec 64} (hf : fits s.dataRegions = true) (hm : Mapped s.data.dmem a 24) (hr : ∀ i < 24, R (a + BitVec.ofNat 64 i)) :
    F192At R s.data.dmem a (f192Of s a).toE := by
  have h := f192At_of_eAt (eAt_mapped hf hm)
  refine ⟨natR h.1 fun i hi ↦ hr i (by omega), natR h.2.1 fun i hi ↦ ?_, natR h.2.2 fun i hi ↦ ?_⟩
  · have := hr (8 + i) (by omega); rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have := hr (16 + i) (by omega); rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- **A `Vec`** of `lenAt s a` elements. -/
theorem vecR_of {α : Type} {elem : DataMem → BitVec 64 → α → Prop} {size : Nat} {a : BitVec 64} {xs : List α} (h : vecRB s rd size a = true) (hl : xs.length = lenAt s a)
    (he : ∀ (i : Nat) (hi : i < xs.length), Mapped s.data.dmem (bufAt s a + BitVec.ofNat 64 (size * i)) size → (∀ j < size, InRegions rd (bufAt s a + BitVec.ofNat 64 (size * i) + BitVec.ofNat 64 j)) →
      elem s.data.dmem (bufAt s a + BitVec.ofNat 64 (size * i)) xs[i]) : VecAt (InRegions rd) size 8 elem s.data.dmem a xs := by
  simp only [vecRB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have hf := fits_of_mapped h1
  have hm := mappedAt_of h1
  have w (o : Nat) (ho : o + 8 ≤ 24) : NatAt (InRegions rd) s.data.dmem (a + BitVec.ofNat 64 o) 8 (wordVal s (a + BitVec.ofNat 64 o) 8) := natR_of (mapped_at hm ho) hf fun i hi ↦ by
    have := inRd_of h3 (i := o + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hp : (bufAt s a).toNat = wordVal s (a + BitVec.ofNat 64 8) 8 := by rw [bufAt, at8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordVal_lt hf _)]
  have w0 := w 0 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at w0
  have hcap : at8 s a 0 = wordVal s a 8 := by rw [at8, show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  refine ⟨_, (bufAt s a).toNat, w0, by rw [hp]; exact w 8 (by decide), by rw [hl]; exact w 16 (by decide), by rw [hl, ← hcap]; exact h4, by rw [← hcap]; exact h5, fun h0 ↦ h6 (BitVec.eq_of_toNat_eq (by simpa using h0)), h7,
    by rw [hl]; exact noWrap_of h8, fun i hi ↦ ?_⟩
  have hi' : i < lenAt s a := hl ▸ hi
  have hle : size * i + size ≤ size * lenAt s a := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi'
  rw [show BitVec.ofNat 64 ((bufAt s a).toNat + size * i) = bufAt s a + BitVec.ofNat 64 (size * i) by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  refine he i hi (mapped_at (mappedAt_of h9) hle) fun j hj ↦ ?_
  rw [Bool.or_eq_true, beq_iff_eq] at h10
  have := inRd_of (h10.resolve_left (by omega)) (i := size * i + j) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem vecE_of {a : BitVec 64} (h : vecRB s rd 24 a = true) : ProverAsm.Statement.VecEAt (InRegions rd) s.data.dmem a (eqEsOf s (bufAt s a) (lenAt s a)) := by
  have hf : fits s.dataRegions = true := by simp only [vecRB, Bool.and_eq_true] at h; exact fits_of_mapped h.1.1.1.1.1.1.1.1.1
  refine vecR_of h (eqEsOf_length ..) fun i hi hm hr ↦ ?_
  simp only [eqEsOf, List.getElem_map, List.getElem_range]
  exact f192R_of hf hm hr

theorem extentAt_of {a : BitVec 64} (h : extentB s rd a = true) : ExtentAt (InRegions rd) s.data.dmem a (extentOf s a) := by
  simp only [extentB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hf : fits s.dataRegions = true := by simp only [vecRB, Bool.and_eq_true] at h1; exact fits_of_mapped h1.1.1.1.1.1.1.1.1.1
  refine ⟨vecR_of h1 (by rw [List.length_map, List.length_range, h2]; rfl) fun i hi hm hr ↦ ?_, wordR_of h3, wordR_of h4⟩
  simp only [List.getElem_map, List.getElem_range, extentOf]
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (wordVal_lt hf _)]
  exact natR_of hm hf hr

theorem gkrWitnessAt_of {a : BitVec 64} (h : gkrWitnessB s rd a = true) : WitnessMAt (InRegions rd) s.data.dmem a (gkrWitnessOf s a) := by
  simp only [gkrWitnessB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨vecR_of h1 (by simp [gkrWitnessOf]) fun i hi _ _ ↦ ?_, ?_, wordR_of h4, wordR_of h5, wordR_of h6⟩
  · simp only [gkrWitnessOf, List.getElem_map, List.getElem_range]
    exact extentAt_of (h2 i (by simpa [gkrWitnessOf] using hi))
  · cases hp : noPadB s a with
    | true =>
      have e : (gkrWitnessOf s a).padding = none := ite_eq_left hp
      rw [e]
      rw [ite_eq_left hp] at h3
      have h3 := wordR_of h3
      rw [show wordVal s (a + BitVec.ofNat 64 24) 8 = ProverAsm.Statement.vecNoneTag from eq_of_beq hp] at h3
      exact h3
    | false =>
      have hn : ¬ noPadB s a = true := by rw [hp]; exact Bool.false_ne_true
      have e : (gkrWitnessOf s a).padding = some (extentOf s (a + BitVec.ofNat 64 24)) := ite_eq_right hn
      rw [e]
      rw [ite_eq_right hn] at h3
      exact extentAt_of h3

theorem outputClaim_of {a : BitVec 64} (h : outputB s rd a = true) :
    ProverAsm.Statement.OutputClaimAt (InRegions rd) s.data.dmem a (outputOf s a).instance (outputOf s a).weights (outputOf s a).blockWeights.toList (outputOf s a).value := by
  simp only [outputB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  simp only [wordRB, Bool.and_eq_true] at h4 h5 h6
  have hf := fits_of_mapped h4.1
  have e (o i : Nat) : a + BitVec.ofNat 64 72 + BitVec.ofNat 64 (o + i) = a + BitVec.ofNat 64 (72 + o) + BitVec.ofNat 64 i := by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have split {P : BitVec 64 → Prop} (p0 : ∀ i < 8, P (a + BitVec.ofNat 64 72 + BitVec.ofNat 64 i)) (p1 : ∀ i < 8, P (a + BitVec.ofNat 64 80 + BitVec.ofNat 64 i)) (p2 : ∀ i < 8, P (a + BitVec.ofNat 64 88 + BitVec.ofNat 64 i)) :
      ∀ i < 24, P (a + BitVec.ofNat 64 72 + BitVec.ofNat 64 i) := fun i hi ↦ by
    by_cases h0 : i < 8
    · exact p0 i h0
    · by_cases h1 : i < 16
      · have := p1 (i - 8) (by omega); rwa [← e 8, show 8 + (i - 8) = i by omega] at this
      · have := p2 (i - 16) (by omega); rwa [← e 16, show 16 + (i - 16) = i by omega] at this
  refine ⟨vecE_of h1, vecE_of h2, vecE_of h3, f192R_of hf ?_ ?_⟩
  · exact split (P := fun p ↦ (s.data.dmem.get? p).isSome) (mappedAt_of h4.1) (mappedAt_of h5.1) (mappedAt_of h6.1)
  · exact split (P := InRegions rd) (fun i hi ↦ inRd_of h4.2 hi) (fun i hi ↦ inRd_of h5.2 hi) fun i hi ↦ inRd_of h6.2 hi

section
variable [Kraken.Labels]

theorem constR_of {l : Label} {n v : Nat} (h : constRB s rd l n v = true) : ConstAt (InRegions rd) s.data.dmem l n v := by
  simp only [constRB, Bool.and_eq_true] at h
  exact ⟨wordAt_of h.1.1, noWrap_of h.1.2, fun i hi ↦ inRd_of h.2 hi⟩

theorem proveVt_of {l tramp : Label} (h : proveVtB s rd l tramp = true) : ProveVt (InRegions rd) s.data.dmem l tramp := by
  simp only [proveVtB, Bool.and_eq_true] at h
  exact ⟨vtableSlot_of h.1.1, noWrap_of h.1.2, fun i hi ↦ inRd_of h.2 hi⟩

theorem roBytes_of {R : Rec} {S : Nat} {h : ProverAsm.Statement.TranscriptTier.PsHeap} {r : BitVec 64 × Nat} (hf : fits s.dataRegions = true)
    (hb : roBytesB R s (S + proveFrame) ((s.reg .rdi, 48) :: (s.reg .rdx, ProverAsm.Statement.TranscriptTier.psSize) :: h.blocks) r = true) {p : BitVec 64} (hp : InRange r.1 r.2 p) :
    RoByte S (s.σP R) (s.disp R) s.scratches.lines h s.data p := by
  simp only [roBytesB, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have hp' : InRegions [r] p := ⟨r, List.mem_singleton_self _, hp⟩
  have h3 := regionsApart_of b3 p hp'
  rw [inRegions_cons, inRegions_cons, not_or, not_or] at h3
  unfold RoByte
  rw [Stop.reg_data, Stop.reg_data]
  exact ⟨offOwn_of b1 hp, offStack_of b2 p hp', h3.1, h3.2.1, h3.2.2, fun hw ↦ regionsApart_of b4 p hp' (w_in hf hw), gotApart_byte (regionsApart_of b5) hp'⟩

/-- **The parts give `ProvePre`**, for a runtime whose invariant holds. -/
theorem provePre_of {R : Rec} {S : Nat} {v : PsView} {rt : Runtime} (h : (proveParts R s S v).all (·.2 ()) = true) (hinv : rt.Inv (s.σP R) s.data.dmem) : Entry (proveCall R s rt S v) := by
  simp only [proveParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a1, a2, a3, a4, a5, ⟨⟨a6, a7⟩, a8⟩, a9, b1, ⟨-, b2⟩, b3, b4, ⟨⟨⟨b5, b6⟩, b7⟩, b8⟩, b9, ⟨⟨⟨c1, c2⟩, c3⟩, ⟨⟨c4, c5⟩, c6⟩⟩, d1, d2, ⟨d3, d4⟩, d5, d6, ⟨d7, d8, d9⟩, ⟨⟨e1, e2⟩, e3⟩, e4, e5, e6, e7, e8, e9, ⟨f1, f2⟩, f3,
    ⟨⟨⟨f4, fn⟩, fr⟩, f5⟩, ⟨f6, f7⟩, ⟨f8, f9⟩, g1, g2, ⟨g3, g4⟩, g5, g6, g7, g8, g9⟩ := h
  have hf := fits_of_mapped d1
  have hksl : (ksOf s (s.reg .rcx) (s.reg .r8).toNat).length = (s.reg .r8).toNat := by simp [ksOf]
  exact {
    rt := rtPreP_of a1 hinv
    big := a2
    df := df_of a3
    rsp16 := by show (rspOf s.data).toNat % 16 = 8; rw [Stop.rsp_data]; exact a4
    got := gotAt_of a5
    shape := ⟨a6, a7, a8⟩
    inst := (eqEsOf_length ..).trans a9
    bws := by show (eqEsOf ..).toArray.size = _; rw [List.size_toArray, eqEsOf_length]; exact b1
    block := by show (ksOf ..).toArray.size = _; rw [List.size_toArray, hksl]; exact b2
    ps := by show ProverAsm.Statement.TranscriptTier.ProverStateAt _ s.data.dmem (reg s.data .rdx) _ _ _ _; rw [Stop.reg_data]; exact psAt_of b3
    witness := by show WitnessMAt _ s.data.dmem (reg s.data .rsi) _; rw [Stop.reg_data]; exact gkrWitnessAt_of b4
    committed := by
      show (reg s.data .r8).toNat = (ksOf s (s.reg .rcx) (s.reg .r8).toNat).toArray.size ∧ SliceAt 8 8 (KAt (InRegions (proveRd s))) s.data.dmem (reg s.data .rcx).toNat (ksOf s (s.reg .rcx) (s.reg .r8).toNat)
      rw [Stop.reg_data, Stop.reg_data, List.size_toArray, hksl]
      obtain ⟨k1, k2, k3, k4⟩ := sliceAt_of b5 b6 b7
      refine ⟨rfl, k1, k2, k3, fun i hi ↦ natR (k4 i hi) fun j hj ↦ ?_⟩
      have := inRd_of b8 (i := 8 * i + j) (by rw [hksl] at hi; omega)
      rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
    output := by show ProverAsm.Statement.OutputClaimAt _ s.data.dmem (reg s.data .r9) _ _ _ _; rw [Stop.reg_data]; exact outputClaim_of b9
    objs := by
      show ∀ q ∈ [(reg s.data .rsi, 88), (reg s.data .r9, 96)], _
      rw [Stop.reg_data, Stop.reg_data]
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨noWrap_of c1, fun i hi ↦ ⟨inRd_of c3 hi, mappedAt_of c2 i hi⟩⟩
      · rw [List.mem_singleton.mp hq]; exact ⟨noWrap_of c4, fun i hi ↦ ⟨inRd_of c6 hi, mappedAt_of c5 i hi⟩⟩
    outMap := by show Mapped _ (reg s.data .rdi) 48; rw [Stop.reg_data]; exact mappedAt_of d1
    psMap := by show Mapped _ (reg s.data .rdx) _; rw [Stop.reg_data]; exact mappedAt_of d2
    gotApart := by show GotApart (reg s.data .rdi) 48 ∧ GotApart (reg s.data .rdx) _; rw [Stop.reg_data, Stop.reg_data]; exact ⟨gotApart_of d3, gotApart_of d4⟩
    rc := rcAt_of d5
    apart := by
      show ProverAsm.Statement.TranscriptTier.Disjoint ((rspOf s.data - BitVec.ofNat 64 (S + proveFrame), S + proveFrame + 8) :: (reg s.data .rdi, 48) :: _ :: (reg s.data .rdx, _) :: _)
      rw [Stop.rsp_data, Stop.reg_data, Stop.reg_data]
      exact disjoint_of d6
    outOwn := by
      show ∀ p, InRange (reg s.data .rdi) 48 p ∨ _ ∨ InRange (reg s.data .rdx) _ p → _
      rw [Stop.reg_data, Stop.reg_data]
      exact fun p hp ↦ hp.elim (offOwn_of d7) fun hp ↦ hp.elim (offOwn_of d8) (offOwn_of d9)
    rd := by
      show ∀ p, InRegions (proveRd s) p → _ ∧ _ ∧ ¬ InRange (reg s.data .rdi) 48 p ∧ ¬ InRange (reg s.data .rdx) _ p ∧ _
      rw [Stop.reg_data, Stop.reg_data]
      intro p hp
      have h3 := regionsApart_of e3 p hp
      rw [inRegions_cons, inRegions_cons, not_or, not_or] at h3
      exact ⟨offOwn_all e1 hp, offStack_of e2 p hp, h3⟩
    rdMap := fun p hp ↦ isSome_of_all e4 hp
    pool := fun hT ↦ ⟨s.pool, s.workers, by
      rw [Bool.or_eq_true, decide_eq_true_eq] at e5
      exact poolAt_of (e5.resolve_left (Nat.not_lt.mpr hT))⟩
    disp := dispAt_of hf e6
    stackX := stackD_of hf e7
    there := fun hT ↦ there_of e8 hT
    objX := by
      show ∀ q, InRange (reg s.data .rdi) 48 q ∨ _ ∨ InRange (reg s.data .rdx) _ q ∨ _ → _
      rw [Stop.reg_data, Stop.reg_data]
      intro q hq hs
      refine regionsApart_of e9 q ?_ (shared_in hf hs)
      rw [inRegions_cons, inRegions_cons, inRegions_cons]
      exact hq
    rdX := fun q hq ↦ ⟨fun hs ↦ regionsApart_of f1 q hq (shared_in hf hs), gotApart_byte (regionsApart_of f2) hq⟩
    one := constR_of f3
    s32 := ⟨⟨wordAt_of f4, noWrap_of fn, fun i hi ↦ roBytes_of hf fr (inRange_add (by decide : 32 < 2 ^ 64) hi)⟩, f5⟩
    s16 := ⟨constR_of f6, f7⟩
    table := ⟨constR_of f8, f9⟩
    eqStack := of_decide_eq_true g1
    hSc := by show 160 ≤ proveSc; decide
    nLog59 := g2
    t220 := ⟨constR_of g3, g4⟩
    perm := constR_of g5
    masks := fun N hN ↦ constR_of (List.all_eq_true.mp g6 N hN)
    vt := proveVt_of g7
    vtS := proveVt_of g8
    vtV := proveVt_of g9 }

end

end

#guard_axioms provePre_of

end ProverX64V3Clmul.Runtime.RealRun
