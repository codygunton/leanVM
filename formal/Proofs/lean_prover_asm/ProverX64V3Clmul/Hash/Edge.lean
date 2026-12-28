module

public import ProverX64V3Clmul.Hash.Head
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: an edge between cuts

- `CutOk C A ws`: a cut of the function: its regions the base ones then the windows `ws`, its label
  regions the copy's, its dirty range the frame, its windows born.
- `base_ghosts`: at such a cut, ghosts 17, 5, 18 to 20 are the frame, the header and the labels'
  addresses.
- `win_old`, `win_new`, `Win.sub`: the old block (outer memory) and a block handed out from the entry
  are windows, and so are their sub-ranges.
- `At2.edge`: a leaf at an internal cut, its windows fresh, its writes in the frame or the windows of
  the block the cuts write (`heap`); `Goal.go` the same as the step's end.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **A cut of the function**: the base regions then the windows `ws`, the copy's label regions, the
frame dirty, the windows born. -/
structure CutOk (C : Copy) (A : Cut2) (ws : List (Nat × Nat)) : Prop where
  rs : A.rs = base5 ++ ws
  labels : A.labels = C.labsI
  dirty : A.dirty = [(0, 0, 112)]
  born : A.born = List.range' 5 ws.length

/-- Window `q` (region `r`) is apart from each of `l` (regions from `r2` on), but for two read-only
ones. -/
def ApW (g : Nat → BitVec 64) (ro : List Nat) (r : Nat) (q : Nat × Nat) :
    Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | r2, q2 :: l => ((r ∉ ro ∨ r2 ∉ ro) → Apart (g q.1) q.2 (g q2.1) q2.2) ∧ ApW g ro r q (r2 + 1) l

/-- The windows `l` (regions from `r` on) are pairwise apart, but for two read-only ones. -/
def PaW (g : Nat → BitVec 64) (ro : List Nat) : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | r, q :: l => ApW g ro r q (r + 1) l ∧ PaW g ro (r + 1) l

/-- An edge's check: `edgeOkF`, and its writes in the frame or in the windows. -/
def eOk (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOkF 21 σ A B 5 S lim && limOk A lim

end

public section

theorem ApW.get {g : Nat → BitVec 64} {ro : List Nat} {r : Nat} {q : Nat × Nat} :
    ∀ {l : List (Nat × Nat)} {r2 : Nat}, ApW g ro r q r2 l → ∀ {j : Nat} {q2 : Nat × Nat},
      l[j]? = some q2 → (r ∉ ro ∨ r2 + j ∉ ro) → Apart (g q.1) q.2 (g q2.1) q2.2
  | [], _, _, _, _, h, _ => by cases h
  | _ :: _, _, h, 0, _, hj, hr => by cases hj; exact h.1 hr
  | _ :: l, r2, h, j + 1, _, hj, hr => ApW.get h.2 (j := j) hj (by
      rwa [show r2 + 1 + j = r2 + (j + 1) by omega])

theorem PaW.get {g : Nat → BitVec 64} {ro : List Nat} :
    ∀ {l : List (Nat × Nat)} {r : Nat}, PaW g ro r l → ∀ {i j : Nat} {q q2 : Nat × Nat}, i < j →
      l[i]? = some q → l[j]? = some q2 → (r + i ∉ ro ∨ r + j ∉ ro) →
      Apart (g q.1) q.2 (g q2.1) q2.2
  | [], _, _, _, _, _, _, _, h, _, _ => by cases h
  | _ :: l, r, h, 0, j + 1, _, _, _, hi, hj, hr => by
    cases hi
    exact ApW.get h.1 (j := j) hj (by rwa [show r + 1 + j = r + (j + 1) by omega])
  | _ :: l, r, h, i + 1, j + 1, _, _, hij, hi, hj, hr => PaW.get h.2 (i := i) (j := j) (by omega) hi hj (by
      rwa [show r + 1 + i = r + (i + 1) by omega, show r + 1 + j = r + (j + 1) by omega])
  | _ :: _, _, _, _, 0, _, _, hij, _, _, _ => absurd hij (by omega)

variable [Kraken.Labels] {C : Copy} {c : Ctx C}

/-- **A sub-range of a window is a window.** -/
theorem Win.sub {d : MachineData} {B b : BitVec 64} {N n : Nat} (h : Win c d B N)
    (h1 : B.toNat ≤ b.toNat) (h2 : b.toNat + n ≤ B.toNat + N) : Win c d b n := by
  have hnw := h.noWrap
  unfold NoWrap at hnw
  have hb : b = B + BitVec.ofNat 64 (b.toNat - B.toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨σ', hl1, hl2, hl3⟩ := h.live
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, fun i hi => ?_, fun q hq => ProverX64V3Clmul.Hash.Apart.sub (h.apart q hq) h1 h2,
    σ', hl1, hl2, fun i hi => ?_⟩
  · rw [hb, addr_add]; exact h.mapped _ (by omega)
  · rw [hb, addr_add]; exact h.born _ (by omega)
  · rw [hb, addr_add]; exact hl3 _ (by omega)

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

/-- A live block handed out from the entry, in `d`, is a window. -/
theorem win_new (he : Entry c) {σ' : RtState} {d : MachineData} {b : BitVec 64} {n : Nat}
    (h : Handed c.n c.σ σ' (fun _ ↦ False) c.m0 d b n) (hn : 0 < n)
    (hat : RtAt c.rt σ' d.dmem) (hl : (b, n) ∈ σ'.live) : Win c d b n := by
  refine ⟨h.1, h.2.1, fun i hi => (heapish_handed h i hi).elim (fun h => .inl (.inl h))
    fun h => .inr (Option.isNone_iff_eq_none.mp h), fun q hq => ?_,
    σ', hat.1, hat.2.1, fun i hi => ⟨_, hl, inRange_add _ hi⟩⟩
  obtain ⟨r, hr⟩ := List.getElem?_of_mem hq
  have hc := he.base_clean (r := r) (b := q.1) (n := q.2) hr
  have : 0 < q.2 := by
    simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
  exact apart_of_heapish hn this (heapish_handed h) hc

/-- The old block, live, is a window. -/
theorem win_old (he : Entry c) {d : MachineData} (hk : Alive c d) {x : Region}
    (hx : x ∈ c.blk) : Win c d x.1 x.2 := by
  have hnw := he.blk_noWrap hx
  have hrg := he.blk_regions hx
  have hx0 : 0 < x.2 := by
    have h0 : c.t.mask ≠ 0 := by intro h; simp [Ctx.blk, block, h] at hx
    simp only [Ctx.blk, block_ne he.ok.e16 h0, List.mem_singleton] at hx
    rw [hx]; unfold blkOf; omega
  obtain ⟨σ', bl, hrt⟩ := hk
  have hxl : x ∈ σ'.live := by rw [hrt.live]; exact List.mem_append_right _ (he.live x hx).1
  refine ⟨(hrt.at'.2.1.2.2 x hxl).1, hnw, fun i hi => .inl (he.out_blk hx hi), fun q hq => ?_,
    σ', hrt.at'.1, hrt.at'.2.1, fun i hi => ⟨x, hxl, inRange_add _ hi⟩⟩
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

variable [Host] {k : Nat} {C : Copy} {c : Ctx C}

/-- **The base ghosts** at a cut over `base5` with the label regions `labsI`. -/
theorem base_ghosts' (ok : C.Ok) {A : Cut2} {ws : List (Nat × Nat)} (hrs : A.rs = base5 ++ ws) (hlb : A.labels = C.labsI) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st c.rel) : g 17 = c.base ∧ g 5 = c.hdr ∧ LabG C g := by
  have hreg : ∀ r, r < 5 → (A.envAt k g st.data).regions[r]? =
      ([(g 17, 120), (g 5, 32), (g 18, 8), (g 19, 8), (g 20, 16)] : List _)[r]? := fun r hr => by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [base5]; omega)]
    rcases r with _ | _ | _ | _ | _ | r <;> rfl
  have hl : ∀ l r, C.labsI.lookup l = some r →
      (A.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec :=
    fun l r h => hA.m.labels l r (by simp only [Cut2.S, init, hlb]; exact h)
  refine ⟨hA.fixed.base_eq, hA.fixed.regs .rdi, ?_, ?_, ?_⟩
  · have := hl (gotLabel "free") 2 rfl; rwa [Env.base_eq (hreg 2 (by decide))] at this
  · have := hl (gotLabel "memmove") 3 rfl; rwa [Env.base_eq (hreg 3 (by decide))] at this
  · have := hl C.pool 4 ok.pool; rwa [Env.base_eq (hreg 4 (by decide))] at this

theorem base_ghosts (ok : C.Ok) {A : Cut2} {ws : List (Nat × Nat)} (cA : CutOk C A ws) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st c.rel) : g 17 = c.base ∧ g 5 = c.hdr ∧ LabG C g := base_ghosts' ok cA.rs cA.labels hA

/-- Ghosts `σ` leaves out keep their values. -/
theorem gOf_keep {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp [gOf, sv, h, Sym.eval]

/-- **A leaf at an internal cut** `B` under `σ`: `B`'s windows fresh (each a window, two apart unless
both read-only), the leaf's writes in the frame or in `A`'s windows `lim` names, which lie in `B`'s
heap. -/
theorem At2.edge (ok : C.Ok) {A B : Cut2} {wsA wsB : List (Nat × Nat)} (cA : CutOk C A wsA) (cB : CutOk C B wsB)
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st c.rel) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : eOk σ A B S lim = true)
    (hwinA : ∀ q ∈ lim, 5 ≤ q.1 → ∀ b n, (A.envAt k g st.data).regions[q.1]? = some (b, n) →
      ∀ i < n, H' (gOf σ (A.envAt k g st.data)) (b + BitVec.ofNat 64 i))
    (hH : ∀ a, H g a → H' (gOf σ (A.envAt k g st.data)) a)
    (hwinB : AllOf (fun q => Win c st'.data (gOf σ (A.envAt k g st.data) q.1) q.2) wsB)
    (happ : PaW (gOf σ (A.envAt k g st.data)) B.ro 5 wsB)
    (hal : AllOf (fun q => q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) B.aliases)
    (hbd : AllOf (fun q => (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
      B.bounds)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize (Out c) H' B P' (gOf σ (A.envAt k g st.data)) st' c.rel := by
  have hrsA := cA.rs
  have hrsB := cB.rs
  simp only [eOk, Bool.and_eq_true] at hok
  obtain ⟨hokF, hlim⟩ := hok
  have hσ : σ.all (fun q => Nat.ble 21 q.1) = true := by
    unfold edgeOkF at hokF
    simp only [Bool.and_eq_true] at hokF
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hk⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hokF
    exact hk
  obtain ⟨h17, h5, hl⟩ := base_ghosts ok cA hA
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
  have hl' : LabG C (gOf σ (A.envAt k g st.data)) := by
    obtain ⟨h18, h19, h20⟩ := hl
    exact ⟨(hkeep 18 (by decide)).trans h18, (hkeep 19 (by decide)).trans h19,
      (hkeep 20 (by decide)).trans h20⟩
  have hget : ∀ {r b n}, 5 ≤ r → (B.regions (gOf σ (A.envAt k g st.data)))[r]? = some (b, n) →
      ∃ q, wsB[r - 5]? = some q ∧ b = gOf σ (A.envAt k g st.data) q.1 ∧ n = q.2 := by
    intro r b n hr hb
    rw [Cut.regions_get, hrsB, List.getElem?_append_right (by simp [base5]; omega)] at hb
    obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hb
    cases hqe
    exact ⟨q, hq, rfl, rfl⟩
  refine At2.next hA hm hpc (edgeOk2_of_edgeOkF hokF) (fresh_win hrsB (fun r h5 hr => ?_) h17' h5' hl'
    (fun r b n hr hb => ?_) fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro => ?_)
    (fun q hq => mem_of_allOf hal hq) (fun q hq => mem_of_allOf hbd hq) (fun a ha => ?_) hP
  · rw [cB.born, List.mem_range'_1]
    rw [hrsB] at hr
    simp only [base5, List.length_append, List.length_cons, List.length_nil] at hr
    omega
  · obtain ⟨q, hq, rfl, rfl⟩ := hget hr hb
    exact mem_of_allOf hwinB (List.mem_of_getElem? hq)
  · obtain ⟨q, hq, rfl, rfl⟩ := hget hr hb
    obtain ⟨q2, hq2, rfl, rfl⟩ := hget hr2 hb2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact happ.get (i := r - 5) (j := r2 - 5) (by omega) hq hq2 (by
        rwa [show 5 + (r - 5) = r by omega, show 5 + (r2 - 5) = r2 by omega])
    · exact (happ.get (i := r2 - 5) (j := r - 5) (by omega) hq2 hq (by
        rw [show 5 + (r - 5) = r by omega, show 5 + (r2 - 5) = r2 by omega]; exact hro.symm)).symm
  rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha
  · rw [List.mem_append] at hq
    have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, 120) := by
      show (A.regions g)[0]? = _
      rw [Cut.regions_get, hrsA]; rfl
    have hframe : q.1 = 0 → q.2.2 ≤ 112 → InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)
        B.dirty a := fun h0 hhi => by
      rw [h0, hb0] at hb
      cases hb
      refine ⟨(0, 0, 112), by rw [cB.dirty]; exact List.mem_singleton_self _, g 17, 120, ?_,
        by simp only; omega, by simp only; omega⟩
      show (B.regions _)[0]? = _
      rw [Cut.regions_get, hrsB]
      simp only [base5, List.cons_append, List.getElem?_cons_zero, Option.map_some]
      rw [hkeep 17 (by decide)]
    rcases hq with hq | hq
    · rw [cA.dirty, List.mem_singleton] at hq
      exact .inl (hframe (by rw [hq]) (by rw [hq]))
    · have hq' := List.all_eq_true.mp hlim q hq
      simp only [limOk', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
      rcases hq' with ⟨h0, hhi⟩ | ⟨h5r, hhi⟩
      · exact .inl (hframe h0 hhi)
      · right
        have hsz := sizeAt_of (c := A.toCut) (g := g) hb
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
        exact hwinA q hq h5r b sz hb i hi
  · exact .inr (hH a ha)

/-- **A walk's leaf leaves the hole alone**: it writes data memory only. -/
theorem leaf_hole {A : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st c.rel) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) : HoleKept st.data st'.data := fun p _ hn => by
  refine (congrArg Option.isNone (hm.outside p fun r b n hr ⟨h1, h2⟩ => ?_)).trans hn
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  have := hA.wf.mapped r b n hr i hi
  rw [Option.isNone_iff_eq_none] at hn
  rw [show (A.envAt k g st.data).mem0 = st.data.dmem from rfl, hn] at this
  cases this

/-- The writes of a leaf an edge check passes. -/
theorem writes_of_ok {σ : List (Nat × Sym)} {A B : Cut2} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : eOk σ A B S lim = true) : writesWithin S lim = true := by
  simp only [eOk, edgeOkF, Bool.and_eq_true] at h
  exact h.1.1.1.2

end

end ProverX64V3Clmul.Hash
