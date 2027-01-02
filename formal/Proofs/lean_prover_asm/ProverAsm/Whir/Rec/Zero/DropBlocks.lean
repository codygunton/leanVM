module

public import ProverAsm.Whir.Rec.Zero.RingsMem
public import ProverX64V3Clmul.DropGlue.Fields.Terms
public import ProverX64V3Clmul.DropGlue.Fields.Named
import ProverAsm.Heavy

/-!
# What the drops of the terms and of the rings' tables free (x86-64)

- `terms_free`: the drop of the `Terms` frees `termsBlocks`, in that order. `terms_reads`, `terms_okAt`: what it reads is in these blocks, and no `Vec` has more elements than its capacity.
- `folds_free`, `fn_okAt`, `fn_within`: the same for the vector of the rings' tables.
- `termsBlocks_move`: the blocks of a `Terms` whose words are copied.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 Kraken.X64
open LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Model.Whir.StackOpen (Terms Ring)
open ProverX64V3Clmul.DropGlue ProverX64V3Clmul.DropGlue.Fields ProverX64V3Clmul.Shim.Drop
open ProverAsm.Model.End (fieldOf)

public section

section
variable {d d' : DataMem} {x y p : BitVec 64} {own : List (BitVec 64 × Nat)}

theorem off_zero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

/-- A `Vec`'s buffer. -/
theorem vec_free (s : Nat) : vecFree d x = (blkAt d x s).map (·.1) := by
  unfold vecFree blkAt fieldOf ptrOf fieldOf
  rw [Nat.mul_zero, off_zero]
  by_cases h : wordOf d x 8 = 0
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem fld_vec (o : Nat) : Fld.free ⟨o, false⟩ d x = vecFree d (off x o) := by
  unfold Fld.free
  exact ite_eq_right Bool.false_ne_true

theorem fld_free (o s : Nat) : Fld.free ⟨o, false⟩ d x = (blkAt d (off x o) s).map (·.1) := by
  rw [fld_vec]
  exact vec_free s

theorem flatMap_fst {α : Type} (l : List α) {f : α → List (BitVec 64)} {g : α → List (BitVec 64 × Nat)} (h : ∀ i, f i = (g i).map (·.1)) : l.flatMap f = (l.flatMap g).map (·.1) := by
  rw [List.map_flatMap]
  exact congrArg (List.flatMap · l) (funext h)

/-- The elements' buffers of a `Vec`. -/
theorem rows_free {R : Rows} {f : BitVec 64 → List (BitVec 64 × Nat)} (h : ∀ z, fsFree R.fs d z = (f z).map (·.1)) : R.free d x = (eachBlocks d (off x R.o) R.sz f).map (·.1) :=
  flatMap_fst _ fun _ ↦ h _

theorem pattern_free (z : BitVec 64) : fsFree tPats.fs d z = (patternBlocks d z).map (·.1) := by
  show fsFree [⟨0, false⟩, ⟨24, false⟩, ⟨48, false⟩, ⟨72, false⟩, ⟨96, false⟩] d z = _
  simp only [fsFree, List.flatMap_cons, List.flatMap_nil, List.append_nil, patternBlocks, List.map_append, List.append_assoc]
  rw [fld_free 0 32, fld_free 24 8, fld_free 48 192, fld_free 72 192, fld_free 96 1, show off z 0 = z from off_zero z]

theorem ring_free (z : BitVec 64) : fsFree [⟨0, false⟩, ⟨24, false⟩, ⟨56, false⟩, ⟨80, false⟩] d z = (ringBlocks d z).map (·.1) := by
  simp only [fsFree, List.flatMap_cons, List.flatMap_nil, List.append_nil, ringBlocks, foldBlocks, List.map_append, List.append_assoc]
  rw [fld_free 0 (24 * 259), fld_free 24 64, fld_free 56 24, fld_free 80 24, show off z 0 = z from off_zero z]

theorem entry_free (z : BitVec 64) : fsFree [⟨0, false⟩, ⟨24, false⟩, ⟨48, false⟩, ⟨72, false⟩, ⟨104, false⟩, ⟨128, false⟩] d z = (entryBlocks d z).map (·.1) := by
  simp only [fsFree, List.flatMap_cons, List.flatMap_nil, List.append_nil, entryBlocks, foldBlocks, off_off, List.map_append, List.append_assoc]
  rw [fld_free 0 24, fld_free 24 24, fld_free 48 (24 * 259), fld_free 72 64, fld_free 104 (24 * 259), fld_free 128 64, show off z 0 = z from off_zero z]

/-- A `Vec` of elements that own `Vec`s, its buffer last. -/
theorem fn_free {f : Fn} {R : Rows} (hf : f.ps = [.rows R, .buf 0]) : f.free d x = R.free d x ++ vecFree d x := by
  unfold Fn.free
  rw [hf, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp only [Part.free]
  rw [off_zero]

theorem fn_reads {f : Fn} {R : Rows} (hf : f.ps = [.rows R, .buf 0]) : f.reads d x = Part.reads d x (.rows R) := by
  unfold Fn.reads
  rw [hf, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp only [Part.reads, List.append_nil]

/-- The rows of a `Ring`, and of an entry of the rings' tables. -/
@[expose] def rRing : Rows := ⟨0, 120, [⟨0, false⟩, ⟨24, false⟩, ⟨56, false⟩, ⟨80, false⟩], 88, 4, false, 1⟩
@[expose] def rFold : Rows := ⟨0, 176, [⟨0, false⟩, ⟨24, false⟩, ⟨48, false⟩, ⟨72, false⟩, ⟨104, false⟩, ⟨128, false⟩], 136, 4, false, 1⟩

theorem rows_free0 {R : Rows} {f : BitVec 64 → List (BitVec 64 × Nat)} (ho : R.o = 0) (h : ∀ z, fsFree R.fs d z = (f z).map (·.1)) : R.free d x = (eachBlocks d x R.sz f).map (·.1) := by
  rw [rows_free h, ho, show off x 0 = x from off_zero x]

/-- **The drop of the `Terms` frees their blocks**, in order. -/
theorem terms_free : termsFree d x = (termsBlocks d x).map (·.1) := by
  have h1 : tPats.free d x = (eachBlocks d (off x 48) 120 (patternBlocks d)).map (·.1) := rows_free pattern_free
  have h2 : rings.free d (off x 72) = (eachBlocks d (off x 72) 120 (ringBlocks d)).map (·.1) ++ (blkAt d (off x 72) 120).map (·.1) := by
    rw [fn_free (R := rRing) rfl, rows_free0 (R := rRing) rfl ring_free, vec_free 120]
    rfl
  have h3 : tRings x = off x 72 := rfl
  unfold termsFree termsBlocks
  rw [h3, h1, h2, fld_free 0 24, fld_free 24 16, fld_free 48 120, fld_free 96 1, show off x 0 = x from off_zero x]
  simp only [List.map_append, List.append_assoc]

/-- **The drop of the vector of the rings' tables.** -/
theorem folds_free : ringFolds.free d x = (eachBlocks d x 176 (entryBlocks d)).map (·.1) ++ (blkAt d x 176).map (·.1) := by
  rw [fn_free (R := rFold) rfl, rows_free0 (R := rFold) rfl entry_free, vec_free 176]
  rfl

/-- What a part reads is in its buffer. -/
theorem rows_reads {R : Rows} (hv : VecOk d (off x R.o)) {r : BitVec 64 × Nat} (hr : r ∈ Part.reads d x (.rows R)) : ∃ b ∈ blkAt d (off x R.o) R.sz, ProverX64V3Clmul.Shim.Drop.Within r.1 r.2 b.1 b.2 := by
  have hr : r ∈ if fieldOf d (off x R.o) 2 = 0 then [] else [(ptrOf d (off x R.o) 1, R.sz * fieldOf d (off x R.o) 2)] := hr
  by_cases h0 : fieldOf d (off x R.o) 2 = 0
  · rw [ite_eq_left h0] at hr; exact absurd hr List.not_mem_nil
  · rw [ite_eq_right h0, List.mem_singleton] at hr
    subst hr
    have hc : fieldOf d (off x R.o) 0 = wordOf d (off x R.o) 8 := by unfold fieldOf; rw [Nat.mul_zero, off_zero]
    have hv : fieldOf d (off x R.o) 2 ≤ wordOf d (off x R.o) 8 := hc ▸ hv
    refine ⟨(ptrOf d (off x R.o) 1, R.sz * wordOf d (off x R.o) 8), ?_, Nat.le_refl _, Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _⟩
    unfold blkAt
    rw [ite_eq_right (by omega)]
    exact List.mem_singleton_self _

/-- The sizes of a `Vec` of elements. -/
theorem vecOk_of {α : Type} {s al : Nat} {elem : BitVec 64 → α → Prop} {xs : List α} (h : VecH own d x s al elem xs) : VecOk d x := by
  obtain ⟨⟨⟨cap, v0, hl, -⟩, -, h16, -⟩, -⟩ := h
  have e0 : fieldOf d x 0 = cap := by unfold fieldOf; rw [Nat.mul_zero, off_zero]; exact usize_word v0
  have e2 : fieldOf d x 2 = xs.length := usize_word h16
  unfold VecOk
  rw [e0, e2]
  exact hl

/-- **What the drop of a `Vec` of elements asks.** -/
theorem fn_okAt {f : Fn} {R : Rows} (hf : f.ps = [.rows R, .buf 0]) (ho : R.o = 0) (h : VecOk d x) : f.okAt d x := fun q hq ↦ by
  rw [hf] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · simp only [Part.ok]
    rw [ho, off_zero]
    exact h
  · simp only [Part.ok]

theorem fn_within {f : Fn} {R : Rows} (hf : f.ps = [.rows R, .buf 0]) (ho : R.o = 0) (h : VecOk d x) {r : BitVec 64 × Nat} (hr : r ∈ f.reads d x) : ∃ b ∈ blkAt d x R.sz, ProverX64V3Clmul.Shim.Drop.Within r.1 r.2 b.1 b.2 := by
  rw [fn_reads hf] at hr
  have h0 : off x R.o = x := by rw [ho]; exact off_zero x
  have := rows_reads (by rw [h0]; exact h) hr
  rwa [h0] at this

theorem terms_okAt {T : Terms} (h : TermsH own d x T) : termsOk d x := ⟨vecOk_of h.pats, fn_okAt (R := rRing) rfl rfl (vecOk_of h.rings)⟩

theorem terms_reads {T : Terms} (h : TermsH own d x T) {r : BitVec 64 × Nat} (hr : r ∈ termsReads d x) : ∃ b ∈ termsBlocks d x, ProverX64V3Clmul.Shim.Drop.Within r.1 r.2 b.1 b.2 := by
  unfold termsReads at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨b, hb, hw⟩ : ∃ b ∈ blkAt d (off x 48) 120, ProverX64V3Clmul.Shim.Drop.Within r.1 r.2 b.1 b.2 := rows_reads (R := tPats) (vecOk_of h.pats) hr
    exact ⟨b, by unfold termsBlocks; simp only [List.mem_append]; exact .inl (.inl (.inl (.inr hb))), hw⟩
  · obtain ⟨b, hb, hw⟩ : ∃ b ∈ blkAt d (off x 72) 120, ProverX64V3Clmul.Shim.Drop.Within r.1 r.2 b.1 b.2 := fn_within (R := rRing) rfl rfl (vecOk_of h.rings) hr
    exact ⟨b, by unfold termsBlocks; simp only [List.mem_append]; exact .inl (.inr hb), hw⟩

/-- **The `Terms` with its own blocks**: what its words name holds what is read of it. -/
theorem termsH_held {T : Terms} (h : TermsH own d x T) : TermsH (termsBlocks d x) d x T := by
  have mem : ∀ {b}, b ∈ blkAt d x 24 ∨ b ∈ eachBlocks d (off x 48) 120 (patternBlocks d) ∨ b ∈ blkAt d (off x 48) 120 ∨ b ∈ eachBlocks d (off x 72) 120 (ringBlocks d) ∨ b ∈ blkAt d (off x 72) 120 → b ∈ termsBlocks d x := fun hb ↦ by
    unfold termsBlocks
    simp only [List.mem_append]
    rcases hb with hb | hb | hb | hb | hb
    · exact .inl (.inl (.inl (.inl (.inl (.inl hb)))))
    · exact .inl (.inl (.inl (.inl (.inr hb))))
    · exact .inl (.inl (.inl (.inr hb)))
    · exact .inl (.inl (.inr hb))
    · exact .inl (.inr hb)
  have pi : ∀ {i : Nat}, i < T.patterns.length → ∀ b ∈ patternBlocks d (off (pw d (off x 48)) (120 * i)), b ∈ termsBlocks d x := fun hi b hb ↦
    mem (.inr (.inl (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (by rw [usize_word h.pats.1.2.2.1]; exact hi), hb⟩)))
  have ri : ∀ {i : Nat}, i < T.rings.length → ∀ b ∈ ringBlocks d (off (pw d (off x 72)) (120 * i)), b ∈ termsBlocks d x := fun hi b hb ↦
    mem (.inr (.inr (.inr (.inl (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (by rw [usize_word h.rings.1.2.2.1]; exact hi), hb⟩)))))
  have pat : ∀ {z : BitVec 64} {p : ProverAsm.Model.Whir.StackOpen.Pattern}, (∀ b ∈ patternBlocks d z, b ∈ termsBlocks d x) → PatH own d z p → PatH (termsBlocks d x) d z p := fun {z p} hz e ↦ by
    obtain ⟨⟨e1, -⟩, ⟨e2, -⟩, e3⟩ := e
    refine ⟨vecH_of (elem := UsizeAt d) ⟨_, e1⟩ (fun b hb ↦ hz b ?_) fun _ _ h ↦ h, vecH_of (elem := fun _ _ ↦ True) ⟨_, e2⟩ (fun b hb ↦ hz b ?_) fun _ _ h ↦ h, e3⟩
    · unfold patternBlocks; simp only [List.mem_append]; exact .inl (.inl (.inl (.inr hb)))
    · unfold patternBlocks; simp only [List.mem_append]; exact .inl (.inl (.inr hb))
  have rng : ∀ {z : BitVec 64} {r : Ring}, (∀ b ∈ ringBlocks d z, b ∈ termsBlocks d x) → RingH own d z r → RingH (termsBlocks d x) d z r := fun {z r} hz e ↦ by
    obtain ⟨⟨e1, -⟩, e2⟩ := e
    refine ⟨vecH_of (elem := EAt d) ⟨_, e1⟩ (fun b hb ↦ hz b ?_) fun _ _ h ↦ h, e2⟩
    unfold ringBlocks; simp only [List.mem_append]; exact .inr hb
  have g1 : VecH (termsBlocks d x) d x 24 8 (EAt d) T.gamma.toList := vecH_of (elem := EAt d) ⟨_, h.gamma.1⟩ (fun b hb ↦ mem (.inl hb)) fun _ _ h ↦ h
  have g2 : VecH (termsBlocks d x) d (off x 48) 120 8 (PatH (termsBlocks d x) d) T.patterns := vecH_of (elem := PatH own d) ⟨_, h.pats.1⟩ (fun b hb ↦ mem (.inr (.inr (.inl hb)))) fun i hi e ↦ pat (pi hi) e
  have g3 : VecH (termsBlocks d x) d (off x 72) 120 8 (RingH (termsBlocks d x) d) T.rings := vecH_of (elem := RingH own d) ⟨_, h.rings.1⟩ (fun b hb ↦ mem (.inr (.inr (.inr (.inr hb))))) fun i hi e ↦ rng (ri hi) e
  exact ⟨g1, g2, g3, h.lane, h.low⟩

/-! ## The blocks of copied words -/

theorem blkAt_moves {s : Nat} (h : Moves d d' x y 24) : blkAt d' y s = blkAt d x s := by
  unfold blkAt
  rw [(h.mono (k := 8) (by decide)).word, (h.sub (o := 8) (k := 8) (by decide)).word]

theorem eachBlocks_moves {s n : Nat} {f f' : BitVec 64 → List (BitVec 64 × Nat)} (h : Moves d d' x y 24) (hs : OwnSame own d d') (hn : wordOf d (off x 16) 8 = n) (hh : Held own (pw d x) (s * n)) (hf : ∀ z, Eqs d d' z s → f' z = f z) :
    eachBlocks d' y s f' = eachBlocks d x s f := by
  unfold eachBlocks
  rw [(h.sub (o := 16) (k := 8) (by decide)).word, (h.sub (o := 8) (k := 8) (by decide)).word, hn]
  refine flat_same fun i hi ↦ hf _ ((Eqs.ofOwn hs hh).sub ?_)
  calc s * i + s = s * (i + 1) := (Nat.mul_succ _ _).symm
    _ ≤ s * n := Nat.mul_le_mul_left _ hi

theorem patternBlocks_eqs (h : Eqs d d' x 120) : patternBlocks d' x = patternBlocks d x := by
  unfold patternBlocks
  rw [blkAt_eqs (h.mono (by decide)), blkAt_eqs (h.sub (o := 24) (k := 24) (by decide)), blkAt_eqs (h.sub (o := 48) (k := 24) (by decide)), blkAt_eqs (h.sub (o := 72) (k := 24) (by decide)), blkAt_eqs (h.sub (o := 96) (k := 24) (by decide))]

theorem ringBlocks_eqs (h : Eqs d d' x 120) : ringBlocks d' x = ringBlocks d x := by
  unfold ringBlocks foldBlocks
  rw [blkAt_eqs (h.mono (by decide)), blkAt_eqs (h.sub (o := 24) (k := 24) (by decide)), blkAt_eqs (h.sub (o := 56) (k := 24) (by decide)), blkAt_eqs (h.sub (o := 80) (k := 24) (by decide))]

/-- **The blocks of a `Terms` whose words are copied** and whose blocks are the same. -/
theorem termsBlocks_move {T : Terms} (hT : TermsH own d x T) (hm : Moves d d' x y 136) (hs : OwnSame own d d') : termsBlocks d' y = termsBlocks d x := by
  have mv : ∀ {o : Nat}, o + 24 ≤ 136 → Moves d d' (off x o) (off y o) 24 := fun ho ↦ hm.sub ho
  have e1 : eachBlocks d' (off y 48) 120 (patternBlocks d') = eachBlocks d (off x 48) 120 (patternBlocks d) := eachBlocks_moves (mv (by decide)) hs (usize_word hT.pats.1.2.2.1) hT.pats.2 fun _ h ↦ patternBlocks_eqs h
  have e2 : eachBlocks d' (off y 72) 120 (ringBlocks d') = eachBlocks d (off x 72) 120 (ringBlocks d) := eachBlocks_moves (mv (by decide)) hs (usize_word hT.rings.1.2.2.1) hT.rings.2 fun _ h ↦ ringBlocks_eqs h
  unfold termsBlocks
  rw [e1, e2, blkAt_moves (hm.mono (by decide)), blkAt_moves (mv (o := 24) (by decide)), blkAt_moves (mv (o := 48) (by decide)), blkAt_moves (mv (o := 72) (by decide)), blkAt_moves (mv (o := 96) (by decide))]

end

#guard_axioms terms_free
#guard_axioms terms_reads
#guard_axioms folds_free
#guard_axioms termsBlocks_move

end

end ProverAsm.Whir.Rec.Zero
