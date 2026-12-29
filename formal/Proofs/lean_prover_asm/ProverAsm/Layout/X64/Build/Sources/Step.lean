module

public import ProverAsm.Layout.X64.Build.Sources.Kit

/-!
# `block_kappa_sources` inlined into `cpu::prove_execution`: a list's extension

`Sta` is the state at a cut of the loop. `Sta.edge` takes it across a walk to a cut, `reserve_step` across a call of
`do_reserve_and_handle`.
-/

namespace ProverAsm.Layout.X64.Sources

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HeapRun
open ProverAsm.Statement.RawVec ProverAsm.Statement.TranscriptTier (VecHdr InRegions)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- **What does not change in the loop**: where the code is, the runtime, the start `m0` with the runtime at `σ0`, the
memory `dT` when the tables were made, the block `tb` of their buffer, and the three lengths that the code keeps. -/
structure Ctx where
  k : Nat
  rt : Runtime
  S : Nat
  σ0 : RtState
  m0 : MachineData
  dT : MachineData
  cap : BitVec 64
  tb : BitVec 64
  n1 : BitVec 64
  n2 : BitVec 64
  n3 : BitVec 64

/-- The ghosts' values: the lists', then the loop's. -/
def lv (L : Lists) : List (Nat × BitVec 64) :=
  [(30, (L 0).h.cap), (31, (L 0).h.ptr), (32, (L 1).h.cap), (33, (L 1).h.ptr), (34, (L 2).h.cap), (35, (L 2).h.ptr)]
@[inherit_doc lv] def Ctx.vals (E : Ctx) : List (Nat × BitVec 64) :=
  [(36, E.cap), (37, E.tb), (38, E.n1), (39, E.n2), (54, E.n3)]

/-- The block of the tables' buffer. -/
def Ctx.blk (E : Ctx) : Blk := (E.tb, 104 * E.cap.toNat)

/-- The lengths of the lists, and the entries that their regions cover, by the list. -/
def Lens.n (l : Lens) (j : Fin 3) : Nat := [l.a, l.b, l.c].getD j 0
@[inherit_doc Lens.n] def Lens.r (l : Lens) (j : Fin 3) : Nat := [l.ra, l.rb, l.rc].getD j 0

/-- **The lists have the lengths of the cut**, and their blocks cover its regions. -/
def Fits (l : Lens) (L : Lists) : Prop :=
  ∀ j, (L j).ws.length = 2 * l.n j ∧ l.n j ≤ (L j).h.cap.toNat ∧ l.r j ≤ (L j).h.cap.toNat

section
variable [Host]

/-- **The state at the cut `c`** with the lists `L` and the tables' blocks `R`. `V` are the values of the ghosts that
belong to the table. -/
structure Sta (E : Ctx) (c : Cut2) (L : Lists) (R : List Blk) (V : List (Nat × BitVec 64)) (g : Nat → BitVec 64)
    (σ : RtState) (st : MachineState) : Prop where
  start : StartOk site E.rt E.S E.σ0 E.m0
  at_ : AtC site E.k E.m0 c g st
  run : Run site E.rt E.S E.σ0 E.m0 [] (blks L ++ R) (txts L ++ txtR E.dT R) σ st.data
  dif : Differ L R
  vals : ∀ p ∈ lv L ++ E.vals ++ V, g p.1 = p.2
  tbl : E.blk ∈ R ∧ 6 ≤ E.cap.toNat

end

/-! ## Checks -/

/-- The substitution `σs` keeps the ghost `j` of the cut `A`. -/
def keepG (σs : List (Nat × Sym)) (A : Cut2) (j : Nat) : Bool :=
  match σs.lookup j with
  | none => true
  | some (.var i) => i == j
  | some (.ptr r o) => o == 0 && (A.rs[r]?).map (·.1) == some j
  | _ => false

/-- An edge keeps the ghosts `js`. -/
def edgeC (σs : List (Nat × Sym)) (A B : Cut2) (Sy : SState) (lim : List (Nat × Nat × Nat)) (js : List Nat) : Bool :=
  sigOk σs && edgeOk2 σs A B site.n0 Sy lim && js.all (keepG σs A)

/-- The ghosts of the lists and of the loop. -/
def gs0 : List Nat := [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 54]

/-- The ghosts of a table. -/
def gsT : List Nat := [40, 41, 42, 43, 44, 45, 46, 47]

theorem site_ok : site.Ok := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem site_pos : ∀ x ∈ site.labT, 0 < x.2 := by decide

theorem lcut_is (i : Nat) (l : Lens) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat)
    (rs : List (Nat × Nat)) (ro : List Nat) : site.IsCut (lcut i l regs words ret rs ro) (l.rs ++ rs) :=
  site.cut_is ..

theorem gOf_keep [Host] {σs : List (Nat × Sym)} {A : Cut2} {j k : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : keepG σs A j = true) : gOf σs (A.envAt k g d) j = g j := by
  unfold keepG at h
  unfold gOf sv
  split at h
  · rename_i he
    rw [he]
    rfl
  · rename_i i he
    rw [he, beq_iff_eq.mp h]
    rfl
  · rename_i r o he
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [he, h.1]
    show (((A.regions g)[r]?).map (·.1)).getD 0 + BitVec.ofInt 64 0 = _
    rw [Cut.regions_get]
    obtain ⟨p, hp, hj⟩ := Option.map_eq_some_iff.mp h.2
    rw [hp]
    show g p.1 + BitVec.ofInt 64 0 = _
    rw [hj]
    exact BitVec.add_zero _
  · cases h

/-! ## The regions -/

section
variable [Host] {E : Ctx} {A B : Cut2} {L L' : Lists} {R : List Blk} {V : List (Nat × BitVec 64)}
  {g : Nat → BitVec 64} {σ : RtState} {st st' : MachineState} {l l' : Lens} {rsA rsB : List (Nat × Nat)}

theorem Sta.val (h : Sta E A L R V g σ st) {j : Nat} {x : BitVec 64} (hj : (j, x) ∈ lv L ++ E.vals ++ V) : g j = x :=
  h.vals _ hj

theorem Sta.ptr (h : ∀ p ∈ lv L ++ E.vals ++ V, g p.1 = p.2) (j : Fin 3) :
    g (30 + 2 * j) = (L j).h.cap ∧ g (31 + 2 * j) = (L j).h.ptr := by
  have : ∀ p ∈ lv L, g p.1 = p.2 := fun p hp => h p (List.mem_append_left _ (List.mem_append_left _ hp))
  match j with
  | 0 => exact ⟨this (30, _) (by simp [lv]), this (31, _) (by simp [lv])⟩
  | 1 => exact ⟨this (32, _) (by simp [lv]), this (33, _) (by simp [lv])⟩
  | 2 => exact ⟨this (34, _) (by simp [lv]), this (35, _) (by simp [lv])⟩

/-- The block of a list with a capacity. -/
theorem blk_mem {x : Lst} (h : 0 < x.h.cap.toNat) : x.blk = [(x.h.ptr, 16 * x.h.cap.toNat)] := by
  unfold Lst.blk VecHdr.block
  rw [ite_eq_right fun he => by rw [he] at h; exact absurd h (Nat.lt_irrefl 0)]

/-- **The regions of a cut of the loop** are in different blocks. `X` are the cut's further regions, in blocks of `R`.
-/
theorem pieces (hla : LiveApart σ st.data.dmem) (hlive : ∀ b ∈ blks L ++ R, b ∈ σ.live) (hd : Differ L R)
    (hv : ∀ p ∈ lv L ++ E.vals ++ V, g p.1 = p.2) (ht : E.blk ∈ R ∧ 6 ≤ E.cap.toNat) (hf : Fits l L)
    {X : List ((Nat × Nat) × Blk)} (hX : ∀ p ∈ X, p.2 ∈ R ∧ p.2 ≠ E.blk ∧ 0 < p.1.2 ∧
      ∃ o, g p.1.1 = p.2.1 + BitVec.ofNat 64 o ∧ o + p.1.2 ≤ p.2.2) (hXd : (X.map (·.2)).Nodup) {ro : List Nat} :
    Pieces site E.S E.σ0 E.m0 σ g (l.rs ++ X.map (·.1)) ro := by
  let P : Fin 3 → List ((Nat × Nat) × Blk) := fun j =>
    if l.r j = 0 then [] else [((31 + 2 * j, 16 * l.r j), ((L j).h.ptr, 16 * (L j).h.cap.toNat))]
  have hP : ∀ j, ∀ p ∈ P j, p.2 ∈ (L j).blk ∧ 0 < p.1.2 ∧
      ∃ o, g p.1.1 = p.2.1 + BitVec.ofNat 64 o ∧ o + p.1.2 ≤ p.2.2 := fun j p hp => by
    have := (hf j).2.2
    simp only [P] at hp
    split at hp
    · cases hp
    · obtain rfl := List.mem_singleton.mp hp
      refine ⟨by rw [blk_mem (by omega)]; exact List.mem_singleton_self _, by simp only; omega, 0, ?_, by
        simp only; omega⟩
      simp only
      rw [(Sta.ptr hv j).2]
      exact (BitVec.add_zero _).symm
  have hPn : ∀ j, ((P j).map (·.2)).Nodup := fun j => by
    simp only [P]
    split
    · exact .nil
    · exact List.nodup_singleton _
  have hPd : ∀ i j, i ≠ j → ∀ a ∈ (P i).map (·.2), ∀ b ∈ (P j).map (·.2), a ≠ b := fun i j hij a ha b hb he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact hd.two i j hij _ (hP i p hp).1 (he ▸ (hP j q hq).1)
  have hPR : ∀ j, ∀ a ∈ (P j).map (·.2), a ∉ R := fun j a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact hd.rest j _ (hP j p hp).1
  have e : l.rs ++ X.map (·.1) = (((37, 624), E.blk) :: (P 0 ++ P 1 ++ P 2 ++ X)).map (·.1) := by
    simp only [Lens.rs, List.map_cons, List.map_append, List.cons_append, P]
    show _ = _ :: ((if l.ra = 0 then _ else _ : List _).map _ ++ (if l.rb = 0 then _ else _ : List _).map _ ++
      (if l.rc = 0 then _ else _ : List _).map _ ++ _)
    split <;> split <;> split <;> rfl
  rw [e]
  have hE : g 37 = E.tb := hv _ (List.mem_append_left _ (List.mem_append_right _ (by simp [Ctx.vals])))
  refine .of_blocks hla (fun p hp => ?_) ?_
  · rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨hlive _ (List.mem_append_right _ ht.1), by decide, 0, hE.trans (BitVec.add_zero _).symm, ?_⟩
      have := ht.2
      simp only [Ctx.blk]
      omega
    · rcases List.mem_append.mp hp with hp | hp
      · have : ∃ j, p ∈ P j := by
          rcases List.mem_append.mp hp with hp | hp
          · exact (List.mem_append.mp hp).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
          · exact ⟨2, hp⟩
        obtain ⟨j, hj⟩ := this
        obtain ⟨h1, h2⟩ := hP j p hj
        exact ⟨hlive _ (List.mem_append_left _ (mem_blks.mpr ⟨j, h1⟩)), h2⟩
      · obtain ⟨h1, -, h2⟩ := hX p hp
        exact ⟨hlive _ (List.mem_append_right _ h1), h2⟩
  · rw [List.map_cons, List.nodup_cons]
    have hXR : ∀ a ∈ X.map (·.2), a ∈ R ∧ a ≠ E.blk := fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact ⟨(hX p hp).1, (hX p hp).2.1⟩
    simp only [List.map_append, List.mem_append, not_or, List.nodup_append]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨⟨hPn 0, hPn 1, hPd 0 1 (by decide)⟩, hPn 2, ?_⟩, hXd, ?_⟩
    · exact fun h => hPR 0 _ h ht.1
    · exact fun h => hPR 1 _ h ht.1
    · exact fun h => hPR 2 _ h ht.1
    · exact fun h => (hXR _ h).2 rfl
    · rintro a (ha | ha) b hb
      · exact hPd 0 2 (by decide) a ha b hb
      · exact hPd 1 2 (by decide) a ha b hb
    · rintro a ((ha | ha) | ha) b hb rfl
      · exact hPR 0 _ ha (hXR _ hb).1
      · exact hPR 1 _ ha (hXR _ hb).1
      · exact hPR 2 _ ha (hXR _ hb).1

/-! ## Walks -/

/-- **A walk's leaf at a cut of the loop.** `hrun` is the run after the walk's writes. -/
theorem Sta.edge (h : Sta E A L R V g σ st) (hA : site.IsCut A rsA) (hB : site.IsCut B (l.rs ++ rsB))
    {Sy : SState} (hm : Match (A.envAt E.k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (E.k + B.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeC σs A B Sy lim gs0 = true)
    (hrun : Run site E.rt E.S E.σ0 E.m0 [] (blks L' ++ R) (txts L' ++ txtR E.dT R) σ st'.data)
    (hL : ∀ j, (L' j).h = (L j).h) (hf : Fits l L') {V' : List (Nat × BitVec 64)}
    (hV : ∀ p ∈ V', gOf σs (A.envAt E.k g st.data) p.1 = p.2) {X : List ((Nat × Nat) × Blk)}
    (hX : ∀ p ∈ X, p.2 ∈ R ∧ p.2 ≠ E.blk ∧ 0 < p.1.2 ∧
      ∃ o, gOf σs (A.envAt E.k g st.data) p.1.1 = p.2.1 + BitVec.ofNat 64 o ∧ o + p.1.2 ≤ p.2.2)
    (hXd : (X.map (·.2)).Nodup) (hXr : X.map (·.1) = rsB) :
    Sta E B L' R V' (gOf σs (A.envAt E.k g st.data)) σ st' := by
  simp only [edgeC, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have hb : ∀ j, (L' j).blk = (L j).blk := fun j => by unfold Lst.blk; rw [hL]
  have hd : Differ L' R := ⟨fun i j hij b => by rw [hb, hb]; exact h.dif.two i j hij b, fun j b => by
    rw [hb]; exact h.dif.rest j b, h.dif.nodup⟩
  have hlv : lv L' = lv L := by unfold lv; rw [hL, hL, hL]
  have hv : ∀ p ∈ lv L' ++ E.vals ++ V', gOf σs (A.envAt E.k g st.data) p.1 = p.2 := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · have hk : keepG σs A p.1 = true := by
        refine List.all_eq_true.mp h3 _ ?_
        rcases List.mem_append.mp hp with hp | hp
        · simp only [lv, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · simp only [Ctx.vals, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gOf_keep hk]
      rw [hlv] at hp
      exact h.vals p (List.mem_append_left _ hp)
    · exact hV p hp
  refine ⟨h.start, edge site_ok h.start site_pos h.at_ hA hB hm hpc (by rw [h1, h2]; rfl) hrun ?_, hrun, hd, hv, h.tbl⟩
  rw [← hXr]
  exact pieces hrun.heap.rtAt.2.1 (fun b hb => hrun.heap.mem_live hb) hd hv h.tbl hf hX hXd

/-- The table's values across an edge that keeps its ghosts. -/
theorem Sta.keepV (h : Sta E A L R V g σ st) {σs : List (Nat × Sym)} (hk : (V.map (·.1)).all (keepG σs A) = true) :
    ∀ p ∈ V, gOf σs (A.envAt E.k g st.data) p.1 = p.2 := fun p hp => by
  rw [gOf_keep (List.all_eq_true.mp hk _ (List.mem_map_of_mem hp))]
  exact h.vals p (List.mem_append_right _ hp)

end

end

end ProverAsm.Layout.X64.Sources
