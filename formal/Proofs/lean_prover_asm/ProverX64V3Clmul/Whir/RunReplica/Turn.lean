module

public import ProverX64V3Clmul.Whir.RunReplica.Sizes
public import ProverX64V3Clmul.Whir.RunReplica.Prod

/-!
# `run_replica`: one turn of a block's loop

The three loops of a block write the next `n` words of each half, or of the upper half alone. Regions `15` and `16` are these words.

- `turnOwn`: the two regions. `turn_load`: what a turn loads. `turn_tw`: the tile after the turn, from the words stored.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.SumStrips ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of load_word)

@[expose] public section

/-- **The places of a turn**: `m` words of each half are done, of halves of `h` words from word `b` of the tile. -/
structure Pl (R : RepAt) (b h m : Nat) (g : Nat → BitVec 64) : Prop where
  g57 : g 57 = R.tile + BitVec.ofNat 64 (8 * (b + m))
  g59 : g 59 = R.tile + BitVec.ofNat 64 (8 * (b + h + m))

end

public section

variable [Host] {R : RepAt} {D : SumData} {c b h m n : Nat} {m0 : MachineData} {S k : Nat} {g : Nat → BitVec 64} {w : Nat → BitVec 64} {t : BitVec 64}
  {st st' : MachineState} {F : Nat} {A : Cut2}

omit [Host] in
theorem turnOwn (hW : NoWrap R.tile (384 * D.rows)) (hp : Pl R b h m g) (hmn : m + n ≤ h) (hn : 0 < n) (hb : b + 2 * h ≤ 48 * D.rows) [Kraken.Labels] :
    OwnOk (Cx R D m0 S) [(57, 8 * n), (59, 8 * n)] g := by
  have e1 : (g 57).toNat = R.tile.toNat + 8 * (b + m) := by rw [hp.g57, ChunkWalk.toNat_off hW (by omega)]
  have e2 : (g 59).toNat = R.tile.toNat + 8 * (b + h + m) := by rw [hp.g59, ChunkWalk.toNat_off hW (by omega)]
  refine ⟨fun p hq ↦ ?_, List.pairwise_pair.mpr (.inl (by rw [e1, e2]; omega))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show Reg (repOwn R D) (g 57) (8 * n)
    rw [hp.g57]
    exact reg_sub hW (by omega) (by omega) fun q hq ↦ hq
  · show Reg (repOwn R D) (g 59) (8 * n)
    rw [hp.g59]
    exact reg_sub hW (by omega) (by omega) fun q hq ↦ hq

/-- **The words that a turn loads** are the halves' next ones. -/
theorem turn_load {p : Nat} (hsA : Shape (L p) [] [(57, 8 * n), (59, 8 * n)] A) (hp : Pl R b h m g) (hmn : m + n ≤ h) (hb : b + 2 * h ≤ 48 * D.rows)
    (hT : TW R (bw w t b h m) (48 * D.rows) st.data.dmem) {l : Nat} (hl : l < n) :
    (Sym.load 15 (8 * l) 8).eval (A.envAt k g st.data) = w (b + (m + l)) ∧ (Sym.load 16 (8 * l) 8).eval (A.envAt k g st.data) = w (b + h + (m + l)) := by
  have hr := bw_rest (w := w) (t := t) (b := b) (h := h) (m := m) (q := m + l) (by omega) (by omega)
  have h15 : (A.envAt k g st.data).base 15 = g 57 := Env.base_eq (hsA.own_get (i := 0) rfl g)
  have h16 : (A.envAt k g st.data).base 16 = g 59 := Env.base_eq (hsA.own_get (i := 1) rfl g)
  constructor
  · refine load_word (b := R.tile + BitVec.ofNat 64 (8 * (b + (m + l)))) ?_ ?_
    · rw [h15, hp.g57, add_ofNat_add]; congr 2; omega
    · rw [← hr.1]; exact hT _ (by omega)
  · refine load_word (b := R.tile + BitVec.ofNat 64 (8 * (b + h + (m + l)))) ?_ ?_
    · rw [h16, hp.g59, add_ofNat_add]; congr 2; omega
    · rw [← hr.2]; exact hT _ (by omega)

/-- A store of a leaf, as a byte of memory. -/
theorem stored {SS : SState} {r N : Nat} {f : Nat → Sym} {a : BitVec 64} {env : Env} {d : MachineData} (hm : Match env SS d) (hr : env.regions[r]? = some (a, N))
    (hst : storesAt r 0 n f SS = true) (hN : 8 * n ≤ N) {s o : Nat} (hs : s < n) (ho : o < 8) :
    d.dmem.get? (a + BitVec.ofNat 64 (8 * s + o)) = some (byteOf ((f s).eval env) o) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hst s (List.mem_range.mpr hs)) o (List.mem_range.mpr ho)
  rw [Nat.zero_add] at h1
  rw [hm.mem r a N hr _ (by omega), memByte, beq_iff_eq.mp h1]

/-- **The tile after a turn.** -/
theorem turn_tw {p : Nat} {lim : List (Nat × Nat × Nat)} (h0 : Ok F (Cx R D m0 S)) (hW : NoWrap R.tile (384 * D.rows)) (hsA : Shape (L p) [] [(57, 8 * n), (59, 8 * n)] A)
    (hp : Pl R b h m g) (hmn : m + n ≤ h) (hb : b + 2 * h ≤ 48 * D.rows) (hT : TW R (bw w t b h m) (48 * D.rows) st.data.dmem) {SS : SState}
    (hm : Match (A.envAt k g st.data) SS st'.data) {f1 f2 : Nat → Sym} (s1 : storesAt 15 0 n f1 SS = true)
    (e1 : ∀ l < n, (f1 l).eval (A.envAt k g st.data) = bw w t b h (m + n) (b + (m + l)))
    (hlim : (lim = [(15, 0, 8 * n), (16, 0, 8 * n)] ∧ storesAt 16 0 n f2 SS = true ∧
        ∀ l < n, (f2 l).eval (A.envAt k g st.data) = bw w t b h (m + n) (b + h + (m + l))) ∨
      (lim = [(15, 0, 8 * n)] ∧ ∀ l < n, bw w t b h (m + n) (b + h + (m + l)) = w (b + h + (m + l))))
    (hs : ∀ q, ¬ scratch m0 S q → ¬ InLim (A.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) :
    TW R (bw w t b h (m + n)) (48 * D.rows) st'.data.dmem := by
  have h15 : (A.envAt k g st.data).regions[15]? = some (g 57, 8 * n) := hsA.own_get (i := 0) rfl g
  have h16 : (A.envAt k g st.data).regions[16]? = some (g 59, 8 * n) := hsA.own_get (i := 1) rfl g
  have v1 : 0 < n → (g 57).toNat = R.tile.toNat + 8 * (b + m) := fun _ ↦ by rw [hp.g57, ChunkWalk.toNat_off hW (by omega)]
  have v2 : 0 < n → (g 59).toNat = R.tile.toNat + 8 * (b + h + m) := fun _ ↦ by rw [hp.g59, ChunkWalk.toNat_off hW (by omega)]
  -- a byte off the turn's words
  have off : ∀ i < 48 * D.rows, ¬ (b + m ≤ i ∧ i < b + m + n) → (lim = [(15, 0, 8 * n), (16, 0, 8 * n)] → ¬ (b + h + m ≤ i ∧ i < b + h + m + n)) → ∀ o < 8,
      st'.data.dmem.get? (R.tile + BitVec.ofNat 64 (8 * i + o)) = st.data.dmem.get? (R.tile + BitVec.ofNat 64 (8 * i + o)) := by
    intro i hi c1 c2 o ho
    obtain ⟨i1, i2⟩ := inTile (D := D) hW (i := i) (o := o) (by omega)
    refine hs _ (fun hsc ↦ (h0.off _ (LibcWitness.scratch_scratchRet hsc)).2 i1) ?_
    rintro ⟨q, hq, bb, sz, hq', h1, h2⟩
    rcases hlim with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have c2 := c2 rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [h15] at hq'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq')
        simp only at h1 h2
        have := v1 (by omega); rw [i2] at h1 h2; omega
      · rw [h16] at hq'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq')
        simp only at h1 h2
        have := v2 (by omega); rw [i2] at h1 h2; omega
    · rw [List.mem_singleton] at hq
      subst hq
      rw [h15] at hq'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq')
      simp only at h1 h2
      have := v1 (by omega); rw [i2] at h1 h2; omega
  intro i hi
  refine ChunkWalk.wordAt_of_bytes fun o ho ↦ ?_
  rw [add_ofNat_add]
  have old := fun (v : BitVec 64) (e : bw w t b h m i = v) ↦ (ChunkWalk.byte_of_word (hT i hi) rfl ho).trans (by rw [e] : _ = some (byteOf v o))
  by_cases c1 : b + m ≤ i ∧ i < b + m + n
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le c1.1
    have hl : l < n := by omega
    have := stored hm h15 s1 (Nat.le_refl _) hl ho
    rw [hp.g57, add_ofNat_add, show 8 * (b + m) + (8 * l + o) = 8 * (b + m + l) + o by omega, e1 l hl] at this
    rw [this, show b + (m + l) = b + m + l by omega]
  · by_cases c2 : b + h + m ≤ i ∧ i < b + h + m + n
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le c2.1
      have hl : l < n := by omega
      rcases hlim with ⟨-, s2, e2⟩ | ⟨rfl, e2⟩
      · have := stored hm h16 s2 (Nat.le_refl _) hl ho
        rw [hp.g59, add_ofNat_add, show 8 * (b + h + m) + (8 * l + o) = 8 * (b + h + m + l) + o by omega, e2 l hl] at this
        rw [this, show b + h + (m + l) = b + h + m + l by omega]
      · rw [off _ hi c1 (fun e ↦ by simp at e) o ho, ← add_ofNat_add, show b + h + m + l = b + h + (m + l) by omega, e2 l hl]
        have hr := bw_rest (w := w) (t := t) (b := b) (h := h) (m := m) (q := m + l) (by omega) (by omega)
        rw [show b + h + m + l = b + h + (m + l) by omega] at old
        exact old _ hr.2
    · rw [off i hi c1 (fun _ ↦ c2) o ho, ← add_ofNat_add, bw_off c1 c2 hmn]
      exact old _ rfl

end

end ProverX64V3Clmul.Whir.RunReplica
