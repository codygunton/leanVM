module

public import ProverX64V3Clmul.Hash.Head
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# The links' `reserve_rehash`, x86v3clmul: an edge between cuts

- `base_ghosts`: at a cut over `base5` with the label regions `labsI`, ghosts 17, 5, 18 to 20 are the
  frame, the header and the labels' addresses.
- `win_old`, `win_new`, `Win.sub`: the old block (outer memory) and a block handed out from the entry
  are windows, and so are their sub-ranges.
- `At2.edge`: a leaf at an internal cut, its windows fresh, its writes in the frame or the windows of
  the block the cuts write (`heap`).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

public section

variable [Kraken.Labels] {c : Ctx}

/-- **A sub-range of a window is a window.** -/
theorem Win.sub {d : MachineData} {B b : BitVec 64} {N n : Nat} (h : Win c d B N)
    (h1 : B.toNat ≤ b.toNat) (h2 : b.toNat + n ≤ B.toNat + N) : Win c d b n := by
  have hnw := h.noWrap
  unfold NoWrap at hnw
  have hb : b = B + BitVec.ofNat 64 (b.toNat - B.toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, fun i hi => ?_, fun q hq => ProverX64V3Clmul.Hash.Apart.sub (h.apart q hq) h1 h2⟩
  · rw [hb, addr_add]; exact h.mapped _ (by omega)
  · rw [hb, addr_add]; exact h.born _ (by omega)

/-- A byte of a block handed out from the entry is heapish. -/
theorem heapish_handed {σ' : RtState} {d : MachineData} {b : BitVec 64} {n : Nat}
    (h : Handed c.n c.σ σ' (fun _ ↦ False) c.m0 d b n) : ∀ i < n, Heapish c (b + BitVec.ofNat 64 i) :=
  fun i hi => ((h.2.2 i hi).1).elim .inl fun h => h.elim .inr False.elim

/-- Heapish bytes and a clean region are apart. -/
theorem apart_of_heapish {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2)
    (h : ∀ i < n, Heapish c (b + BitVec.ofNat 64 i)) (hc : Clean c b2 n2) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  rcases h i hi with h | h
  · exact hc.2.2 j hj (by rw [← hj']; exact .inl h)
  · have h' : c.m0.dmem.get? (b + BitVec.ofNat 64 i) = none := Option.isNone_iff_eq_none.mp h
    have := hc.2.1 j hj
    rw [← hj', h'] at this
    exact absurd this (by decide)

/-- A block handed out from the entry, in `d`, is a window. -/
theorem win_new (he : Entry c) {σ' : RtState} {d : MachineData} {b : BitVec 64} {n : Nat}
    (h : Handed c.n c.σ σ' (fun _ ↦ False) c.m0 d b n) (hn : 0 < n) : Win c d b n := by
  refine ⟨h.1, h.2.1, fun i hi => (heapish_handed h i hi).elim (fun h => .inl (.inl h))
    fun h => .inr (Option.isNone_iff_eq_none.mp h), fun q hq => ?_⟩
  obtain ⟨r, hr⟩ := List.getElem?_of_mem hq
  have hc := he.base_clean (r := r) (b := q.1) (n := q.2) hr
  have : 0 < q.2 := by
    simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
  exact apart_of_heapish hn this (heapish_handed h) hc

/-- The old block, in memory that keeps the entry's, is a window. -/
theorem win_old (he : Entry c) {d : MachineData} (hk : Kept c.m0.dmem d.dmem) {x : Region}
    (hx : x ∈ c.blk) : Win c d x.1 x.2 := by
  have hnw := he.blk_noWrap hx
  have hrg := he.blk_regions hx
  have hx0 : 0 < x.2 := by
    have h0 : c.t.mask ≠ 0 := by intro h; simp [Ctx.blk, block, h] at hx
    simp only [Ctx.blk, block_ne h0, List.mem_singleton] at hx
    rw [hx]; omega
  refine ⟨mapped_kept hk (he.live x hx).2.1, hnw, fun i hi => .inl (he.out_blk hx hi), fun q hq => ?_⟩
  simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hst := he.stack_apart (List.mem_append_left _ hrg)
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · unfold Apart at hst ⊢; simp only at hst ⊢; omega
  · exact (he.hdr_apart (List.mem_cons_of_mem _ (List.mem_append_left _ hrg))).symm
  · exact apart_of_bytes (n2 := 8) hx0 (by decide) fun i hi => he.got.2.1 x (he.live x hx).1 "free" (by decide) i hi
  · exact apart_of_bytes (n2 := 8) hx0 (by decide) fun i hi =>
      he.got.2.1 x (he.live x hx).1 "memmove" (by decide) i hi
  · exact he.rest_apart hrg he.pool_mem

end

public section

/-- What `cutOk` says of a cut. -/
theorem cutOk_spec {A : Cut2} (h : cutOk A = true) :
    A.rs = base5 ++ A.rs.drop 5 ∧ A.labels = labsI ∧ (∀ q ∈ A.dirty, q = (0, 0, 112)) ∧
      ∀ r, 5 ≤ r → r < A.rs.length → r ∈ A.born := by
  simp only [cutOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨by rw [← h1, List.take_append_drop], h2, fun q hq => by
    simpa using List.all_eq_true.mp h3 q hq, fun r h5 hr => ?_⟩
  have := List.all_eq_true.mp h4 r (List.mem_range.mpr hr)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
  exact this.resolve_left (by omega)

variable [Host] {k : Nat} {c : Ctx}

/-- **The base ghosts** at a cut over `base5` with the label regions `labsI`. -/
theorem base_ghosts {A : Cut2} {ws : List (Nat × Nat)} (hrs : A.rs = base5 ++ ws)
    (hlab : A.labels = labsI) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st) : g 17 = c.base ∧ g 5 = c.hdr ∧ LabG g := by
  have hreg : ∀ r, r < 5 → (A.envAt k g st.data).regions[r]? =
      ([(g 17, 120), (g 5, 32), (g 18, 8), (g 19, 8), (g 20, 16)] : List _)[r]? := fun r hr => by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [base5]; omega)]
    rcases r with _ | _ | _ | _ | _ | r <;> rfl
  have hl : ∀ l r, (l, r) ∈ labsI → (A.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec :=
    fun l r h => hA.m.labels l r (by
      simp only [Cut2.S, init, hlab]
      simp only [labsI, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
  refine ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, ?_, ?_, ?_⟩
  · have := hl (gotLabel "free") 2 (by simp [labsI]); rwa [Env.base_eq (hreg 2 (by decide))] at this
  · have := hl (gotLabel "memmove") 3 (by simp [labsI]); rwa [Env.base_eq (hreg 3 (by decide))] at this
  · have := hl linksPoolLabel 4 (by simp [labsI]); rwa [Env.base_eq (hreg 4 (by decide))] at this

/-- Ghosts `σ` leaves out keep their values. -/
theorem gOf_keep {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp [gOf, sv, h, Sym.eval]

/-- **A leaf at an internal cut** `B` under `σ`: `B`'s windows fresh (each a window, two apart unless
both read-only), the leaf's writes in the frame or in `A`'s windows `lim` names, which lie in `B`'s
heap. -/
theorem At2.edge {A B : Cut2} (hcA : cutOk A = true) (hcB : cutOk B = true)
    (hdB : B.dirty = [(0, 0, 112)])
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : (edgeOkF 21 σ A B 5 S lim && limOk A lim) = true)
    (hwinA : ∀ q ∈ lim, 5 ≤ q.1 → ∀ b n, (A.envAt k g st.data).regions[q.1]? = some (b, n) →
      ∀ i < n, H' (gOf σ (A.envAt k g st.data)) (b + BitVec.ofNat 64 i))
    (hH : ∀ a, H g a → H' (gOf σ (A.envAt k g st.data)) a)
    (hwinB : ∀ r b n, 5 ≤ r → (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      Win c st'.data b n)
    (happ : ∀ r r2 b n b2 n2, 5 ≤ r → 5 ≤ r2 → r ≠ r2 →
      (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      (B.regions (gOf σ (A.envAt k g st.data)))[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart b n b2 n2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize (Out c) H' B P' (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hrsA, hlabA, hdA, -⟩ := cutOk_spec hcA
  obtain ⟨hrsB, -, -, hbornB⟩ := cutOk_spec hcB
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hokF, hlim⟩ := hok
  have hσ : σ.all (fun q => Nat.ble 21 q.1) = true := by
    unfold edgeOkF at hokF
    simp only [Bool.and_eq_true] at hokF
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hk⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hokF
    exact hk
  obtain ⟨h17, h5, hl⟩ := base_ghosts hrsA hlabA hA
  have hkeep : ∀ j, j < 21 → gOf σ (A.envAt k g st.data) j = g j := fun j hj => by
    rw [gOf_keep]; · rfl
    rw [List.lookup_eq_none_iff]
    intro q hq
    have := List.all_eq_true.mp hσ q hq
    simp only [Nat.ble_eq] at this
    simp only [bne_iff_ne, ne_eq]
    omega
  have h17' : gOf σ (A.envAt k g st.data) 17 = c.base := (hkeep 17 (by decide)).trans h17
  have h5' : gOf σ (A.envAt k g st.data) 5 = c.hdr := (hkeep 5 (by decide)).trans h5
  have hl' : LabG (gOf σ (A.envAt k g st.data)) := by
    obtain ⟨h18, h19, h20⟩ := hl
    exact ⟨(hkeep 18 (by decide)).trans h18, (hkeep 19 (by decide)).trans h19,
      (hkeep 20 (by decide)).trans h20⟩
  refine At2.next hA hm hpc (edgeOk2_of_edgeOkF hokF)
    (fresh_win hrsB hbornB h17' h5' hl' hwinB happ) hal hbd (fun a ha => ?_) hP
  rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha
  · rw [List.mem_append] at hq
    have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, 120) := by
      show (A.regions g)[0]? = _
      rw [Cut.regions_get, hrsA]; rfl
    have hframe : q.1 = 0 → q.2.2 ≤ 112 → InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)
        B.dirty a := fun h0 hhi => by
      rw [h0, hb0] at hb
      cases hb
      refine ⟨(0, 0, 112), by rw [hdB]; exact List.mem_singleton_self _, g 17, 120, ?_,
        by simp only; omega, by simp only; omega⟩
      show (B.regions _)[0]? = _
      rw [Cut.regions_get, hrsB]
      simp only [base5, List.cons_append, List.getElem?_cons_zero, Option.map_some]
      rw [hkeep 17 (by decide)]
    rcases hq with hq | hq
    · exact .inl (hframe (by rw [hdA q hq]) (by rw [hdA q hq]))
    · have hq' := List.all_eq_true.mp hlim q hq
      simp only [limOk', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
      rcases hq' with ⟨h0, hhi⟩ | ⟨h5r, hhi⟩
      · exact .inl (hframe h0 hhi)
      · right
        have hsz := sizeAt_of (c := A.toCut) (g := g) hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
        exact hwinA q hq h5r b sz hb i hi
  · exact .inr (hH a ha)

end

end ProverX64V3Clmul.Hash
