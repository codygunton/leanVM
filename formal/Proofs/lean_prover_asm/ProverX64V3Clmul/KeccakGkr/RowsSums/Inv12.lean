module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.State
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl12

/-!
# `Closure12`: what its cuts say

- `Hyp`: a claim of the job on `open`'s row closure at the addresses `A`, with the inputs `I`;
- `cst`, `cstS`: the ghosts that name the job's objects, from the entry and from the slot's cut on; `objB`, `objS`: the regions' objects;
- `P23` to `P938`: the facts of the cuts between two rows.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE

@[expose] public section

variable [Kraken.Labels]

/-- **The claim's hypotheses.** -/
structure Hyp (x : Cx) (A : OpenAddrs) (I : OpenIn) : Prop extends Good x where
  hsrc : x.src = openSrc A x.n I
  hlc : x.lc = tabL
  hfsz : x.fsz = fsz

variable (x : Cx) (A : OpenAddrs) (I : OpenIn)

/-- The objects of the regions `1` to `9`, and the chain's words. -/
def cst : List (Nat × BitVec 64) :=
  [(5, x.E.env), (18, addrOf tabL), (19, addrOf (workerId ++ "@TLSLD")), (20, x.E.view), (21, x.E.run + 16#64), (22, x.E.mrc), (23, x.E.fcl),
    (24, x.E.rowsV), (25, A.cl), (31, x.E.slots), (32, BitVec.ofNat 64 x.T), (33, x.E.rowsP), (35, BitVec.ofNat 64 x.n), (53, A.claim),
    (55, BitVec.ofNat 64 x.c.stop), (81, A.packV), (82, A.eqV), (83, A.inV), (84, A.gp), (85, A.sumsV)]

/-- The slot, and the vectors' headers and `gamma`. -/
def cstH : List (Nat × BitVec 64) :=
  [(26, x.sl), (40, A.packV + 8#64), (41, A.eqV + 8#64), (42, A.inV + 8#64), (43, A.sumsV + 8#64), (44, A.gp)]

/-- The headers' words and `gamma`'s limbs. -/
def cstW : List (Nat × BitVec 64) :=
  [(45, A.packP), (46, BitVec.ofNat 64 A.packN), (47, A.eqP), (48, BitVec.ofNat 64 A.eqN), (49, A.inP), (50, BitVec.ofNat 64 A.inN),
    (51, A.sumsP), (52, BitVec.ofNat 64 A.sumsN), (133, I.gamma.c0), (134, I.gamma.c1), (135, I.gamma.c2)]

/-- All of them, with the frame's words of the slot's address. -/
def cstS : List (Nat × BitVec 64) := (39, x.sl) :: (29, x.sl + 8#64) :: cst x A ++ (cstH x A ++ cstW A I)

/-- The read-only regions from the entry on, and from the slot's cut on. -/
def rosB : List (Nat × Nat) := restRs ++ [(18, 16), (19, 16)]
def rosS : List (Nat × Nat) := rosB ++ [(40, 16), (41, 16), (42, 16), (43, 16), (44, 24)]

/-- The facts of every cut from `c48` on. -/
structure Base (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep x d
  cs : Holds g (cstS x A I)
  tag : Tag x (g 80)

/-- Chunk `t`'s offsets. -/
structure Off (t : Nat) (g : Nat → BitVec 64) : Prop where
  g62 : g 62 = BitVec.ofNat 64 t
  g57 : g 57 = BitVec.ofNat 64 (49152 * t)
  g56 : g 56 = BitVec.ofNat 64 (24576 * t)
  g58 : g 58 = BitVec.ofNat 64 (24576 * t + 40)
  g59 : g 59 = BitVec.ofNat 64 (49152 * t + 88)
  g60 : g 60 = BitVec.ofNat 64 (1024 * t)

/-- Chunk `t` is the claim's, its rows' address and count. -/
structure Chk (t : Nat) (g : Nat → BitVec 64) : Prop extends Off t g where
  t1 : x.c.start ≤ t
  t2 : t < x.c.stop
  g54 : g 54 = x.E.rowsP + BitVec.ofNat 64 (96 * (1024 * t))
  g61 : g 61 = BitVec.ofNat 64 (3 * (chunkLen x.n t / 2))
  g64 : g 64 = BitVec.ofNat 64 (chunkLen x.n t)

/-- At `c23`: the slot is as at the entry, its words the ghosts'. -/
structure P23 (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep x d
  cs : Holds g (cst x A)
  ch : Holds g (cstH x A)
  cw : Holds g (cstW A I)
  sl : ∀ q, x.Own q → d.dmem.get? q = x.m0.dmem.get? q
  w80 : ∀ i < 8, d.dmem.get? (x.sl + BitVec.ofNat 64 i) = some (Sym.byteOf (g 80) i)
  ws : ∀ j < 12, ∀ i < 8, d.dmem.get? (x.sl + BitVec.ofNat 64 (8 + 8 * j + i)) = some (Sym.byteOf (g (180 + j)) i)

structure P48 (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base x A I g d where
  acc : AccS g (accAt x x.c.start)

structure P96 (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base x A I g d, Off t g where
  t1 : x.c.start ≤ t
  t2 : t < x.c.stop
  accR : AccF g (accAt x t)
  accS : AccS g (accAt x t)
  rows : RowsTo x d.dmem (rowChunk * t)

/-- After the division. -/
structure P111 (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends P96 x A I t g d where
  g86 : g 86 = BitVec.ofNat 64 (x.n / 1024)
  g87 : g 87 = BitVec.ofNat 64 (x.n % 1024)

/-- At pair `p` of chunk `t`. -/
structure P159 (t p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base x A I g d, Chk x t g where
  hp : p < chunkLen x.n t / 2
  accR : AccR g (pairAt x t p)
  accS : AccS g (pairAt x t p)
  rows : RowsTo x d.dmem (rowChunk * t + 2 * p)
  g63 : g 63 = x.E.rowsP + BitVec.ofNat 64 (96 * (1024 * t) + 192 * (chunkLen x.n t / 2))
  g65 : g 65 = BitVec.ofNat 64 (2 * p)
  g66 : g 66 = BitVec.ofNat 64 (48 * p)

structure P705 (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base x A I g d, Chk x t g where
  accR : AccF g (accAt x (t + 1))
  accS : AccS g (accAt x (t + 1))
  rows : RowsTo x d.dmem (rowChunk * t + 2 * (chunkLen x.n t / 2))

/-- At the last single row, step `s` of the job. -/
structure P732 (t s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base x A I g d, Off t g where
  t1 : x.c.start ≤ t
  t2 : t < x.c.stop
  hs : s + 1 = rowChunk * t + chunkLen x.n t
  accR : AccF g (accAt x (t + 1))
  accS : AccS g (accAt x (t + 1))
  rows : RowsTo x d.dmem s
  g76 : g 76 = BitVec.ofNat 64 s
  g77 : g 77 = BitVec.ofNat 64 (48 * s)
  g78 : g 78 = BitVec.ofNat 64 (24 * s)
  g79 : g 79 = x.E.rowsP + BitVec.ofNat 64 (96 * s)
  g88 : g 88 = x.E.rowsP + BitVec.ofNat 64 (96 * s + 96)

structure P84 (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base x A I g d, Off t g where
  t1 : x.c.start ≤ t
  t2 : t < x.c.stop
  accR : AccF g (accAt x (t + 1))
  accS : AccS g (accAt x (t + 1))
  rows : RowsTo x d.dmem (rowChunk * t + chunkLen x.n t)

structure P938 (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base x A I g d where
  accS : AccS g (accAt x x.c.stop)
  rows : RowsTo x d.dmem (min (rowChunk * x.c.stop) x.n)

end

public section

variable [Kraken.Labels] {x : Cx} {A : OpenAddrs} {I : OpenIn} {g g' : Nat → BitVec 64} {d : MachineData}

theorem Hyp.src_inv (h : Hyp x A I) : (openSrc A x.n I).Inv x.m0.dmem := h.hsrc ▸ h.inv.srcInv

/-- A byte that the row closure reads. -/
theorem Hyp.rd (h : Hyp x A I) {q : BitVec 64} (hq : (openSrc A x.n I).Rd q) : x.R q :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (h.hsrc ▸ hq)))))))

/-- **The regions of every cut are objects that the closure reads.** -/
theorem Hyp.objB (h : Hyp x A I) (hc : Holds g (cst x A)) : ∀ p ∈ rosB, Obj x (g p.1) p.2 := by
  have hs := h.src_inv
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -, -⟩ := h.inv.noWrap
  have hcl : NoWrap A.cl 48 := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have v : ∀ {j : Nat} {b : BitVec 64}, (j, b) ∈ cst x A → g j = b := fun hm ↦ hc _ hm
  rw [h.hlc] at n7
  intro p hp
  simp only [rosB, restRs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [v (j := 5) (b := x.E.env) (by simp [cst])]
    exact obj_of n1 (by decide) fun q hq ↦ .inl hq
  · rw [v (j := 20) (b := x.E.view) (by simp [cst])]
    exact obj_of n2 (by decide) fun q hq ↦ .inr (.inl hq)
  · rw [v (j := 21) (b := x.E.run + 16#64) (by simp [cst])]
    exact obj_of n3 (by decide) fun q hq ↦ .inr (.inr (.inl hq))
  · rw [v (j := 22) (b := x.E.mrc) (by simp [cst])]
    exact obj_of n4 (by decide) fun q hq ↦ .inr (.inr (.inr (.inl hq)))
  · rw [v (j := 23) (b := x.E.fcl) (by simp [cst])]
    exact obj_of n5 (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inl hq))))
  · rw [v (j := 24) (b := x.E.rowsV) (by simp [cst])]
    exact obj_of n6 (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inl hq)))))
  · rw [v (j := 25) (b := A.cl) (by simp [cst])]
    exact obj_of hcl (by decide) fun q hq ↦ h.rd (.inl hq)
  · rw [v (j := 18) (b := addrOf tabL) (by simp [cst])]
    exact obj_of n7 (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by rw [h.hlc]; exact hq))))))))
  · rw [v (j := 19) (b := addrOf (workerId ++ "@TLSLD")) (by simp [cst])]
    exact obj_of n8 (by decide) fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))

theorem Holds.base (h : Holds g (cstS x A I)) : Holds g (cst x A) := fun p hp ↦
  h p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))

theorem Holds.head (h : Holds g (cstS x A I)) : Holds g (cstH x A) := fun p hp ↦
  h p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hp))))

/-- The constants that a pair's code uses, by their places. -/
theorem Holds.vals (h : Holds g (cstS x A I)) : g 53 = A.claim ∧ g 45 = A.packP ∧ g 47 = A.eqP ∧ g 49 = A.inP ∧ g 51 = A.sumsP ∧
    g 46 = BitVec.ofNat 64 A.packN ∧ g 48 = BitVec.ofNat 64 A.eqN ∧ g 50 = BitVec.ofNat 64 A.inN ∧ g 52 = BitVec.ofNat 64 A.sumsN :=
  have at' : ∀ (i : Nat) {p : Nat × BitVec 64}, (cstS x A I)[i]? = some p → g p.1 = p.2 := fun _ _ hi ↦ h _ (List.mem_of_getElem? hi)
  ⟨at' 15 rfl, at' 28 rfl, at' 30 rfl, at' 32 rfl, at' 34 rfl, at' 29 rfl, at' 31 rfl, at' 33 rfl, at' 35 rfl⟩

theorem Hyp.objS (h : Hyp x A I) (hb : Holds g (cst x A)) (hc : Holds g (cstH x A)) : ∀ p ∈ rosS, Obj x (g p.1) p.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, n2, n3, n4, n5, n6, -⟩ := h.src_inv
  have v : ∀ {j : Nat} {b : BitVec 64}, (j, b) ∈ cstH x A → g j = b := fun hm ↦ hc _ hm
  have hd : ∀ {a : BitVec 64}, NoWrap a 24 → NoWrap (a + 8#64) 16 := fun hn ↦ (noWrap_sub (o := 8) hn (by decide) (by decide)).1
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h.objB hb p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [v (j := 40) (b := A.packV + 8#64) (by simp [cstH])]
    exact obj_of (hd n2) (by decide) fun q hq ↦ h.rd (.inr (.inr (.inl hq)))
  · rw [v (j := 41) (b := A.eqV + 8#64) (by simp [cstH])]
    exact obj_of (hd n3) (by decide) fun q hq ↦ h.rd (.inr (.inr (.inr (.inl hq))))
  · rw [v (j := 42) (b := A.inV + 8#64) (by simp [cstH])]
    exact obj_of (hd n4) (by decide) fun q hq ↦ h.rd (.inr (.inr (.inr (.inr (.inl hq)))))
  · rw [v (j := 43) (b := A.sumsV + 8#64) (by simp [cstH])]
    exact obj_of (hd n5) (by decide) fun q hq ↦ h.rd (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  · rw [v (j := 44) (b := A.gp) (by simp [cstH])]
    exact obj_of n6 (by decide) fun q hq ↦ h.rd (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))

/-- **The regions of a cut outside a pair's code.** -/
theorem Hyp.regsH (h : Hyp x A I) (hb : Holds g (cst x A)) (hc : Holds g (cstH x A)) {B : Cut2} (hB : regsC fsz B rosS [(26, 104)] = true) : Regs x B g := by
  refine Regs.of (by rw [h.hfsz]; exact hB) (h.objS hb hc) (fun p hp ↦ ?_) fun p hp p' hp' hne ↦ ?_
  · rw [List.mem_singleton] at hp
    subst hp
    rw [hc (26, x.sl) (by simp [cstH])]
    exact h.slotW
  · rw [List.mem_singleton] at hp hp'
    exact absurd (hp.trans hp'.symm) hne

theorem Hyp.regsS (h : Hyp x A I) (hc : Holds g (cstS x A I)) {B : Cut2} (hB : regsC fsz B rosS [(26, 104)] = true) : Regs x B g :=
  h.regsH (Holds.base hc) (Holds.head hc) hB

/-- The ghosts of `cstS`. -/
@[expose] def keysS : List Nat :=
  [39, 29, 5, 18, 19, 20, 21, 22, 23, 24, 25, 31, 32, 33, 35, 53, 55, 81, 82, 83, 84, 85, 26, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 133, 134,
    135, 80]

/-- An edge's ghosts `σ` leave them. -/
@[expose] def keepC (σ : List (Nat × Sym)) : Bool := keysS.all fun j ↦ decide (sv σ j = .var j)

theorem keepC_eq {σ : List (Nat × Sym)} (h : keepC σ = true) {env : Env} : (∀ p ∈ cstS x A I, gOf σ env p.1 = env.vars p.1) ∧
    gOf σ env 80 = env.vars 80 := by
  have e : ∀ j ∈ keysS, gOf σ env j = env.vars j := fun j hj ↦ by
    have := of_decide_eq_true (List.all_eq_true.mp h j hj)
    unfold gOf
    rw [this]
    rfl
  refine ⟨fun p hp ↦ e _ ?_, e 80 (by decide)⟩
  have hk : (cstS x A I).map (·.1) ++ [80] = keysS := rfl
  rw [← hk]
  exact List.mem_append_left _ (List.mem_map_of_mem hp)

end

public section

variable [Host] {x : Cx} {A : OpenAddrs} {I : OpenIn} {k : Nat} {g : Nat → BitVec 64} {st st1 : MachineState} {A' B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {S : SState}

/-- **What a leaf that writes only the frame keeps.** -/
theorem Hyp.leafS (h : Hyp x A I) (hA : At2 k x.m0 x.fsz x.Out noH A' P g st) (hR : Regs x A' g) (hm : Match (A'.envAt k g st.data) S st1.data)
    (hw : writesWithin S limF = true) : (Keep x st.data → Keep x st1.data) ∧ SameOutside st.data.dmem st1.data.dmem (scratch x.m0 x.S) := by
  have hl : limC x.fsz A' limF limF = true := by rw [h.hfsz]; rfl
  obtain ⟨h1, h2⟩ := leafX h.toGood hA hR hm hw hl
  refine ⟨h1, h2.mono fun a ha ↦ ha.elim id fun ⟨q, hq, h0, _⟩ ↦ ?_⟩
  rw [show limF = [(0, 0, 416)] from rfl, List.mem_singleton] at hq
  subst hq
  exact absurd h0 (by decide)

/-- Writes in the claim's stack keep the rows. -/
theorem Hyp.rowsF (h : Hyp x A I) {d d' : DataMem} (hs : SameOutside d d' (scratch x.m0 x.S)) {N : Nat} (hN : RowsTo x d N) : RowsTo x d' N :=
  hN.keep hs fun p hp hr ↦ absurd (.inr (.inl hr)) (h.off p (LibcWitness.scratch_scratchRet hp))

/-- **An edge between two cuts outside a pair's code**, to `B`. -/
theorem Hyp.edgeS (h : Hyp x A I) (hA : At2 k x.m0 x.fsz x.Out noH A' P g st) (hB : Base x A I g st.data) (hR : Regs x A' g)
    (hm : Match (A'.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat}
    (hok : edgeC σ A' B p S limF limF [] = true) (hrB : regsC fsz B rosS [(26, 104)] = true) (hk : keepC σ = true)
    (hP : Base x A I (gOf σ (A'.envAt k g st.data)) st1.data → (∀ N, RowsTo x st.data.dmem N → RowsTo x st1.data.dmem N) →
      P' (gOf σ (A'.envAt k g st.data)) st1.data) : At2 k x.m0 x.fsz x.Out noH B P' (gOf σ (A'.envAt k g st.data)) st1 := by
  obtain ⟨h1, h2⟩ := h.leafS hA hR hm (edgeC_low hok).1
  obtain ⟨e1, e2⟩ := keepC_eq (x := x) (A := A) (I := I) hk (env := A'.envAt k g st.data)
  have hc : Holds (gOf σ (A'.envAt k g st.data)) (cstS x A I) := hB.cs.keep e1
  exact edgeX h.toGood hA hR hm hpc hok (by rw [h.hfsz]; rfl) (h.regsS hc hrB) (fun q hq ↦ by cases hq)
    (hP ⟨h1 hB.keep, hc, e2 ▸ hB.tag⟩ fun N hN ↦ h.rowsF h2 hN)

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
