module

public import ProverX64V3Clmul.Whir.SumStrips.Rep

/-!
# The sparse transform's second pass: adding a replica

- `sw`: the sum's words after `n + 1` replicas. `sum_words`: after all of them they are the model's sum's.
- `BW`: the words of a buffer. `Kd`: the strips of `kept` that are done. `Hd`, `Sm`: a strip's start, and the sum after some replicas.
- `addLoop`: a loop that adds a buffer to the sum, twelve words or three at a turn.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ofNat_inj conds_mem ev_eq ev_ult ev_ptr wordAt_of_bytes byte_of_word load_word xor64 add64 sub64 and64 limb limb_add)
open ProverX64V3Clmul.Whir.RunReplica (tw tileAfter runReplica_eq rowsT rowsT_size rowsT_get steps steps_size stored storesAt reg_sub noOwn at_of sCut)
open ProverAsm.Model.Whir.Induce (runReplica pass2Task)

@[expose] public section

/-- **The sum's words** after the replicas `0` to `n`. -/
def sw (D : SumData) (s : Nat) : Nat → Nat → BitVec 64
  | 0, i => tw (tileAfter D s 0) i
  | n + 1, i => sw D s n i ^^^ tw (tileAfter D s (n + 1)) i

/-- The words of the buffer `b`. -/
def BW (b : BitVec 64 × Nat) (w : Nat → BitVec 64) (n : Nat) (d : DataMem) : Prop := ∀ i < n, WordAt d (b.1 + BitVec.ofNat 64 (8 * i)) 8 (w i).toNat

/-- **The strips before `s` are done.** -/
def Kd (A : SumAt) (D : SumData) (c : Claim) (s : Nat) (d : DataMem) : Prop :=
  ∀ u < D.keep, c.start ≤ SumData.strip u → SumData.strip u < s → ∀ o < 24, d.get? (A.kept + BitVec.ofNat 64 (24 * u + o)) = some ((D.new u).toBytes.getD o 0)

/-- **At the start of strip `s`.** -/
structure Hd (A : SumAt) (D : SumData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (s : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends Buf c b1 b2 g where
  g53 : g 53 = BitVec.ofNat 64 s
  ge : c.start ≤ s
  lt : s < c.stop
  done : Kd A D c s d

/-- **The sum of the replicas `0` to `n`** is in the first buffer. -/
structure Sm (A : SumAt) (D : SumData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (s n : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends Hd A D c b1 b2 s g d where
  sum : BW b1 (sw D s n) (48 * D.rows) d

/-- **Before the call for replica `n + 1`.** -/
structure Nx (A : SumAt) (D : SumData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (s n : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends Sm A D c b1 b2 s n g d where
  g56 : g 56 = BitVec.ofNat 64 (n + 1)
  next : n + 1 < 2 ^ D.R

/-- And after it. -/
structure Tl (A : SumAt) (D : SumData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (s n : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends Nx A D c b1 b2 s n g d where
  tile : BW b2 (tw (tileAfter D s (n + 1))) (48 * D.rows) d

/-- The sum's words when `m` of them are added. -/
def mw (D : SumData) (s n m i : Nat) : BitVec 64 := if i < m then sw D s (n + 1) i else sw D s n i

/-- **After `m` words**, `t` turns of `e` elements are left; `o` is the offset that the code adds to its counter. -/
structure Ad (A : SumAt) (D : SumData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (s n e o m t : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends Hd A D c b1 b2 s g d where
  g56 : g 56 = BitVec.ofNat 64 (n + 1)
  next : n + 1 < 2 ^ D.R
  g57 : g 57 = b1.1 + BitVec.ofNat 64 (8 * m)
  g58 : g 58 = b2.1 + BitVec.ofNat 64 (8 * m)
  g59 : g 59 = BitVec.ofNat 64 (8 * m + o)
  g60 : g 60 = BitVec.ofNat 64 (e * t)
  left : m + 3 * (e * t) = 48 * D.rows
  sum : BW b1 (mw D s n m) (48 * D.rows) d
  tile : BW b2 (tw (tileAfter D s (n + 1))) (48 * D.rows) d

/-- **After a replica is added**: the next one, or the sum is there. -/
def RepEnd [Host] (A : SumAt) (D : SumData) (c : Claim) (m : MachineData) (S k : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) (b1 b2 : BitVec 64 × Nat) (s n : Nat)
    (st : MachineState) : Prop :=
  (∃ g, AT A D c m S k bs d cG (Nx A D c b1 b2 s n) g st) ∨ (n + 1 = 2 ^ D.R ∧ ∃ g, AT A D c m S k bs d cS (Sm A D c b1 b2 s n) g st)

end

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem} {b1 b2 b : BitVec 64 × Nat} {s n : Nat}

/-! ## The model -/

/-- The tile before a replica does not matter. -/
theorem runReplica_any (D : SumData) (s r : Nat) (hp : (D.plans.getD r []).length = D.k) {T : Array E} (hT : T.size = 2 ^ D.k * 16) :
    runReplica D.occ D.stage D.plans D.k (2 ^ D.k) (2 ^ D.k * 1024) 16 s T r = tileAfter D s r := by
  unfold tileAfter
  rw [runReplica_eq _ _ _ _ _ _ _ hT hp, runReplica_eq _ _ _ _ _ _ _ (by rw [Array.size_replicate]) hp]
  congr 1
  refine Array.ext (by rw [rowsT_size, rowsT_size, hT, Array.size_replicate]) fun i h1 h2 ↦ ?_
  rw [rowsT_size, hT] at h1
  have hr : i / 16 < 2 ^ D.k := by omega
  have e1 := rowsT_get D.occ D.stage (2 ^ D.k) s r T hT hr (Nat.mod_lt i (show 0 < 16 by decide))
  have e2 := rowsT_get D.occ D.stage (2 ^ D.k) s r (Array.replicate (2 ^ D.k * 16) 0) (by rw [Array.size_replicate]) hr (Nat.mod_lt i (show 0 < 16 by decide))
  rw [show i / 16 * 16 + i % 16 = i by omega] at e1 e2
  rw [Array.getD_eq_getD_getElem?] at e1 e2
  rw [Array.getElem?_eq_getElem (by rw [rowsT_size, hT]; exact h1)] at e1
  rw [Array.getElem?_eq_getElem (by rw [rowsT_size, Array.size_replicate]; exact h1)] at e2
  exact e1.trans e2.symm

theorem tileAfter_size (D : SumData) (s r : Nat) (hp : (D.plans.getD r []).length = D.k) : (tileAfter D s r).size = 2 ^ D.k * 16 := by
  unfold tileAfter
  rw [runReplica_eq _ _ _ _ _ _ _ (by rw [Array.size_replicate]) hp, steps_size, rowsT_size, Array.size_replicate]

/-- **After all replicas the words are the model's sum's.** -/
theorem sum_words (f : D.Fit) (s : Nat) : ∀ i < 48 * D.rows, tw (D.sum s) i = sw D s (2 ^ D.R - 1) i := by
  have hpl : ∀ r < 2 ^ D.R, (D.plans.getD r []).length = D.k := fun r hr ↦ by
    have hl : r < D.plans.length := by rw [f.plans.1]; exact hr
    rw [List.getD_eq_getElem _ _ hl]; exact f.plans.2 _ (List.getElem_mem hl)
  have h0 := Nat.two_pow_pos D.R
  have acc : ∀ n, n + 1 ≤ 2 ^ D.R →
      let r := (List.range' 1 n).foldl (fun (acc : Array E × Array E) rep ↦
        let tile := runReplica D.occ D.stage D.plans D.k (2 ^ D.k) (2 ^ D.k * 1024) 16 s acc.2 rep
        (Array.zipWith (· + ·) acc.1 tile, tile))
        (runReplica D.occ D.stage D.plans D.k (2 ^ D.k) (2 ^ D.k * 1024) 16 s (Array.replicate (2 ^ D.k * 16) 0) 0, Array.replicate (2 ^ D.k * 16) 0)
      r.1.size = 2 ^ D.k * 16 ∧ r.2.size = 2 ^ D.k * 16 ∧ ∀ i < 48 * D.rows, tw r.1 i = sw D s n i := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨tileAfter_size D s 0 (hpl 0 h0), by simp, fun i _ ↦ rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range' 1 n).foldl _ _ = a at i1 i2 i3 ⊢
      rw [show 1 + 1 * n = n + 1 by omega]
      simp only
      rw [runReplica_any D s (n + 1) (hpl _ (by omega)) i2]
      have hz := tileAfter_size D s (n + 1) (hpl _ (by omega))
      refine ⟨by rw [Array.size_zipWith, i1, hz, Nat.min_self], hz, fun i hi ↦ ?_⟩
      have e48 : 48 * D.rows = 48 * 2 ^ D.k := rfl
      have hx : i / 3 < 2 ^ D.k * 16 := by omega
      show limb ((Array.zipWith (· + ·) a.1 (tileAfter D s (n + 1))).getD (i / 3) 0) (i % 3) = sw D s n i ^^^ tw (tileAfter D s (n + 1)) i
      have e : (Array.zipWith (· + ·) a.1 (tileAfter D s (n + 1))).getD (i / 3) 0 = a.1.getD (i / 3) 0 + (tileAfter D s (n + 1)).getD (i / 3) 0 := by
        simp only [Array.getD_eq_getD_getElem?]
        rw [Array.getElem?_zipWith, Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]; rfl
      rw [e, limb_add, ← i3 i hi]; rfl
  have := (acc (2 ^ D.R - 1) (by omega)).2.2
  exact this

/-! ## The memory -/

theorem BW.congr {w w' : Nat → BitVec 64} {N : Nat} (h : BW b w N d) (e : ∀ i < N, w i = w' i) : BW b w' N d := fun i hi ↦ e i hi ▸ h i hi

/-- The same words in later memory. -/
theorem BW.keep {w : Nat → BitVec 64} {N : Nat} {d' : DataMem} (h : BW b w N d) (hN : NoWrap b.1 b.2) (hn : 8 * N ≤ b.2) (hs : ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) : BW b w N d' :=
  fun i hi ↦ (h i hi).of_agree fun o ho ↦ hs _ (by rw [add_ofNat_add, inRange_iff hN, toNat_off hN (by omega)]; omega)

theorem Kd.keep {d' : DataMem} (h : Kd A D c s d) (hkp : A.kept.toNat + 24 * D.keep < 2 ^ 64) (hs : s ≤ c.stop) (e : ∀ q, sumW A D c q → d'.get? q = d.get? q) : Kd A D c s d' := fun u hu h1 h2 o ho ↦ by
  refine (e _ ?_).trans (h u hu h1 h2 o ho)
  have hx : (A.kept + BitVec.ofNat 64 (24 * u + o) - A.kept).toNat = 24 * u + o := by
    have : 24 * u + o < 24 * D.keep := by omega
    generalize 24 * D.keep = K at *
    bv_omega
  unfold sumW
  rw [hx, show (24 * u + o) / 24 = u by omega]
  exact ⟨by omega, h1, by omega⟩

theorem Clm.keep [Kraken.Labels] (h : Clm A D c m S) {s : Nat} {d' : DataMem} (hk : Kd A D c s d) (hs : s ≤ c.stop) (e : ∀ q, sumW A D c q → d'.get? q = d.get? q) : Kd A D c s d' :=
  hk.keep h.inv.place.kept hs e

section
variable [Kraken.Labels]

/-- The replicas are few. -/
theorem Clm.reps (h : Clm A D c m S) : 2 ^ D.R < 2 ^ 60 := by
  have h1 := h.inv.place.stage
  rw [h.inv.fit.stage] at h1
  unfold NoWrap at h1
  have h2 : 2 ^ D.R * 1 ≤ 2 ^ D.R * (2 ^ D.k * 1024) := Nat.mul_le_mul_left _ (by have := Nat.two_pow_pos D.k; omega)
  have h3 : 2 ^ D.R * 1024 ≤ 2 ^ D.R * (2 ^ D.k * 1024) := Nat.mul_le_mul_left _ (by have := Nat.two_pow_pos D.k; omega)
  generalize 2 ^ D.R * (2 ^ D.k * 1024) = X at *
  omega

/-- **Two blocks.** -/
structure Two (A : SumAt) (D : SumData) (b1 b2 : BitVec 64 × Nat) (bs : List (BitVec 64 × Nat)) : Prop where
  m1 : b1 ∈ bs
  m2 : b2 ∈ bs
  n1 : b1.2 = 24 * El D
  n2 : b2.2 = 24 * El D
  ap : Apart b1.1 b1.2 b2.1 b2.2

end

/-- Words of a changed buffer. -/
theorem BW.upd {w v : Nat → BitVec 64} {N m n : Nat} {d' : DataMem} (h : BW b w N d) (off : ∀ i < N, ¬ (m ≤ i ∧ i < m + n) → ∀ o < 8,
      d'.get? (b.1 + BitVec.ofNat 64 (8 * i + o)) = d.get? (b.1 + BitVec.ofNat 64 (8 * i + o)))
    (new : ∀ l < n, ∀ o < 8, d'.get? (b.1 + BitVec.ofNat 64 (8 * (m + l) + o)) = some (byteOf (v (m + l)) o))
    (e : ∀ i < N, ¬ (m ≤ i ∧ i < m + n) → v i = w i) : BW b v N d' := by
  intro i hi
  refine wordAt_of_bytes fun o ho ↦ ?_
  rw [add_ofNat_add]
  by_cases hc : m ≤ i ∧ i < m + n
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hc.1
    exact new l (by omega) o ho
  · rw [off i hi hc o ho, e i hi hc, ← add_ofNat_add]
    exact byte_of_word (h i hi) rfl ho

section
variable [Host] {k : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {A' : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop}

/-- The bytes that a turn writes. -/
theorem inLim13 {q : BitVec 64} {j N e : Nat} {own : List (Nat × Nat)} (hsA : Shape L [] ((j, N) :: own) A') (h : InLim (A'.envAt k g st.data) [(13, 0, e)] q) :
    (g j).toNat ≤ q.toNat ∧ q.toNat < (g j).toNat + e := by
  obtain ⟨p, hp, bb, sz, hq, h1, h2⟩ := h
  rw [List.mem_singleton] at hp
  subst hp
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ((hsA.own_get (i := 0) rfl g).symm.trans hq))
  simp only at h1 h2
  omega

end

end

end ProverX64V3Clmul.Whir.SumStrips
