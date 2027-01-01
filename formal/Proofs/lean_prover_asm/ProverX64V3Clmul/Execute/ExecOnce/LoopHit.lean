module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopElse
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): after `bcmp` (551), the name found (586)

- `fresh_twoW`: the windows of a cut on two ranges of the function's blocks, apart, that the next steps write;
- `HitH`: the pops' and the ids' buffers, two blocks, every id of the map below the pops' count;
- `HitG`: at 586, the name's id `w`, its pops' word (region 12) and the slot of the part's next id (region 13);
- `c551_step`: the same name, to 586 (the index's panic, 3311, is dead); another, as after another length (`AftMiss`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- **The two buffers a hit writes**: the pops' words, `np` of them, and the part's ids, `j` so far. -/
structure HitH (bl : List Region) (g1 : Nat → BitVec 64) (tm : String → Option Nat) (Xp Xi : Region) (np j : Nat) :
    Prop where
  pB : Xp ∈ bl
  iB : Xi ∈ bl
  ne : Xp ≠ Xi
  p1 : g1 60 = Xp.1
  i1 : g1 72 = Xi.1
  cnt : g1 61 = BitVec.ofNat 64 np
  len : g1 74 = BitVec.ofNat 64 j
  lt : np < 2 ^ 64
  pLe : 8 * np ≤ Xp.2
  iLe : 4 * j + 4 ≤ Xi.2
  ids : ∀ s w, tm s = some w → w < np

/-- **At 586**: the name's id `w`. -/
structure HitG (g1 : Nat → BitVec 64) (e p : BitVec 64) (s : String) (v : Nat) (ctrl : BitVec 64)
    (t : HashTable.RawTable String Nat) (n w j : Nat) (Xp Xi : Region) (g : Nat → BitVec 64) : Prop where
  pr : ProbeG g1 e p s v ctrl t n g
  id : g 130 = BitVec.ofNat 64 w
  id' : g 162 = BitVec.ofNat 64 w
  pop : g 131 = Xp.1 + BitVec.ofNat 64 (8 * w)
  slot : g 132 = Xi.1 + BitVec.ofNat 64 (4 * j)

def σHt : List (Nat × Sym) :=
  [(130, .load 13 16 4), (162, .load 13 16 4),
    (131, .bin .add .W64 (.var 60) (.bin .mul .W64 (.load 13 16 4) (.lit 8))),
    (132, .bin .add .W64 (.var 72) (.bin .mul .W64 (.var 74) (.lit 4)))]

end

public section

theorem ok_c551E : edgeOk2 σHt c551 c586 12 wk551.S0 lim0 = true ∧
    edgeOk2 [(125, clrS)] c551 b537 12 wk551.S1 lim0 = true ∧
    edgeOk2 [] c551 c612 12 wk551.S2 lim0 = true ∧ edgeOk2 σGr c551 p525 12 wk551.S3 lim0 = true := ok_c551F

section
variable [Kraken.Labels] {E : Env}

/-- `testl %eax, %eax`. -/
theorem zero32 (j : Nat) : (zeroS (.var j)).eval E = decide ((E.vars j).setWidth 32 = 0) := by
  simp only [zeroS, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, BitVec.and_self]
  rw [show low .W32 (ext .W32 (low .W32 (E.vars j))) = low .W32 (E.vars j) by simp [low, ext],
    show low .W32 (BitVec.ofNat 64 0) = 0 from rfl, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact Iff.rfl

end

theorem mul_ofNat (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (b * a) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g g1 : Nat → BitVec 64} {st : MachineState}

/-- **The windows of a cut on two ranges of the function's blocks**, apart, both to be written. -/
theorem fresh_twoW (he : Entry c) (hl : EoLabs c) {A B : Cut2} {mA : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hlb : A.labels = labels2) {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st)
    {w1 n1 w2 n2 : Nat} (hrsB : B.rs = rs2 ++ [(w1, n1), (w2, n2)]) (hborn : B.born = [12, 13])
    {g' : Nat → BitVec 64} (hg : ∀ q ∈ rs2, g' q.1 = g q.1) (h1 : 0 < n1) (h2 : 0 < n2) {d : MachineData}
    (hap : Apart (g' w1) n1 (g' w2) n2)
    (H1 : NoWrap (g' w1) n1 ∧ Mapped d.dmem (g' w1) n1 ∧ ∀ i < n1, c.fr.Heapish (g' w1 + BitVec.ofNat 64 i))
    (H2 : NoWrap (g' w2) n2 ∧ Mapped d.dmem (g' w2) n2 ∧ ∀ i < n2, c.fr.Heapish (g' w2 + BitVec.ofNat 64 i)) :
    Fresh2 c.m0 d c.fr.Out B g' 12 := by
  have hpos : ∀ q ∈ rs2, 0 < q.2 := by decide
  have old : ∀ r b sz, r < 12 → (B.regions g')[r]? = some (b, sz) →
      (A.envAt k g st.data).regions[r]? = some (b, sz) ∧ 0 < sz := fun r b sz hr hb ↦ by
    have hr2 : r < rs2.length := hr
    rw [Cut.regions_get, hrsB, List.getElem?_append_left hr2, List.getElem?_eq_getElem hr2] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    rw [hg _ (List.getElem_mem hr2)] at hb
    refine ⟨?_, hb.2 ▸ hpos _ (List.getElem_mem hr2)⟩
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hrsA, List.getElem?_append_left hr2, List.getElem?_eq_getElem hr2]
    simp only [Option.map_some, hb.1, hb.2]
  have hlen : ∀ r b sz, (B.regions g')[r]? = some (b, sz) → r < 14 := fun r b sz h ↦ by
    by_contra hc
    rw [Cut.regions_get, hrsB, List.getElem?_eq_none (show 14 ≤ r by omega)] at h
    cases h
  have r12 : (B.regions g')[12]? = some (g' w1, n1) := by
    rw [Cut.regions_get, hrsB]
    rfl
  have r13 : (B.regions g')[13]? = some (g' w2, n2) := by
    rw [Cut.regions_get, hrsB]
    rfl
  have b12 : (12 : Nat) ∈ B.born := by rw [hborn]; decide
  have b13 : (13 : Nat) ∈ B.born := by rw [hborn]; decide
  -- a window against the first twelve regions
  have low : ∀ x sz, 0 < sz → (∀ i < sz, c.fr.Heapish (x + BitVec.ofNat 64 i)) → ∀ r2 b sz2, r2 < 12 →
      (B.regions g')[r2]? = some (b, sz2) → Apart x sz b sz2 := fun x sz hsz a3 r2 b sz2 h hb ↦ by
    obtain ⟨h3, h4⟩ := old r2 b sz2 h hb
    exact Fr.apart_of_heapish hsz h4 a3 (rs2_base_clean he hl hrsA hlb hA h h3)
  have out : ∀ x sz, (∀ i < sz, c.fr.Heapish (x + BitVec.ofNat 64 i)) → ∀ i < sz,
      c.fr.Out (x + BitVec.ofNat 64 i) ∨ c.m0.dmem.get? (x + BitVec.ofNat 64 i) = none := fun x sz a3 i hi ↦
    (a3 i hi).elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr (Option.isNone_iff_eq_none.mp h)
  intro r hr b sz hb
  have h14 := hlen r b sz hb
  rcases (by omega : r = 12 ∨ r = 13) with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r12.symm.trans hb))
    refine ⟨H1.2.1, H1.1, fun r2 b2 sz2 hne hb2 _ ↦ ?_, fun h ↦ absurd b12 h, fun _ ↦ out _ _ H1.2.2⟩
    have := hlen r2 b2 sz2 hb2
    rcases (by omega : r2 < 12 ∨ r2 = 13) with h | rfl
    · exact low _ _ h1 H1.2.2 r2 b2 sz2 h hb2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r13.symm.trans hb2))
      exact hap
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r13.symm.trans hb))
    refine ⟨H2.2.1, H2.1, fun r2 b2 sz2 hne hb2 _ ↦ ?_, fun h ↦ absurd b13 h, fun _ ↦ out _ _ H2.2.2⟩
    have := hlen r2 b2 sz2 hb2
    rcases (by omega : r2 < 12 ∨ r2 = 12) with h | rfl
    · exact low _ _ h2 H2.2.2 r2 b2 sz2 h hb2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (r12.symm.trans hb2))
      exact Apart.symm' hap

/-- **Two of the function's blocks are apart.** -/
theorem blocks_apart {σ' : RtState} {d : MachineData} (hrt : c.fr.RtNow σ' bl d) {x y : Region} (hx : x ∈ bl)
    (hy : y ∈ bl) (hne : x ≠ y) : Apart x.1 x.2 y.1 y.2 :=
  ProverAsm.Runtime.pairwise_of_mem (fun x y h ↦ by unfold Apart at h ⊢; omega) hrt.at'.2.1.2.1
    ((hrt.live x).mpr (.inl hx)) ((hrt.live y).mpr (.inl hy)) hne

variable {X Xp Xi : Region} {o : Nat} {e p ctrl : BitVec 64} {s : String} {v n m b np j : Nat}
  {t : HashTable.RawTable String Nat} {tm : String → Option Nat}

/-- **551's step**: the name found, to 586; another name, past the match. -/
theorem c551_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hM : HeldM c bl M) (hT : TabIn bl M ctrl t tm)
    (hE : TabEnt M ctrl t) (hS : Seen t s n) (hL : Left t s n m) (hG : BktG g1 e p s v ctrl t n m b g)
    (hiff : (g 129).setWidth 32 = 0 ↔ t.key (grpI t s n b) = s) (hH : HitH bl g1 tm Xp Xi np j)
    (hA : AtD k c D c551 (PAft c g0 bl M) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AftMiss k c D g0 g1 bl M e p s v ctrl t tm n m st' ∨
      ∃ w g', tm s = some w ∧ HitG g1 e p s v ctrl t n w j Xp Xi g' ∧ AtD k c D c586 (PAft c g0 bl M) g' st') st := by
  have hP : PAft c g0 bl M g st.data := hA.p
  obtain ⟨k0, k1, k2, k3⟩ := ok_c551E
  have hz : (zeroS (.var 129)).eval (c551.envAt k g st.data) = decide (t.key (grpI t s n b) = s) :=
    (zero32 (E := c551.envAt k g st.data) 129).trans (decide_eq_decide.mpr hiff)
  have hkey : (zeroS (.var 129)).eval (c551.envAt k g st.data) = false → t.key (grpI t s n b) ≠ s := fun h ↦
    of_decide_eq_false (hz.symm.trans h)
  -- the bucket's id
  obtain ⟨q, -, hq⟩ := hE (grpI t s n b) Nat.and_le_right (hL.full hT.rep hG.bit)
  obtain ⟨-, -, w16, -⟩ := hq _ hP.mem
  have b13 : (c551.envAt k g st.data).base 13 = g 128 :=
    Env.base_eq (show (c551.envAt k g st.data).regions[13]? = some (g 128, 24) from rfl)
  have l16 : (c551.envAt k g st.data).load 13 16 4 = BitVec.ofNat 64 (t.val (grpI t s n b)) := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, b13, hG.bkt]
    exact congrArg (BitVec.ofNat 64) w16.2
  have hfound : t.key (grpI t s n b) = s → tm s = some (t.val (grpI t s n b)) := hL.hit hT.rep hG.bit
  generalize t.val (grpI t s n b) = w at l16 hfound
  have g61 : g 61 = BitVec.ofNat 64 np := (hG.mt.pr.gh.keep 61 (by decide)).trans hH.cnt
  have hidx : w < np → (SBool.or (.cmp .ult .W64 (.var 61) (.load 13 16 4))
      (.cmp .eq .W64 (.var 61) (.load 13 16 4))).eval (c551.envAt k g st.data) = false := fun hw ↦ by
    have hnp := hH.lt
    show ((low .W64 (g 61)).ult (low .W64 ((c551.envAt k g st.data).load 13 16 4)) ||
      (low .W64 (g 61) == low .W64 ((c551.envAt k g st.data).load 13 16 4))) = false
    rw [low_W64, low_W64, l16, g61, Bool.or_eq_false_iff]
    constructor
    · unfold BitVec.ult
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnp, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)]
      exact decide_eq_false (by omega)
    · rw [beq_eq_false_iff_ne]
      intro h
      have := ofNat_eq hnp (by omega : w < 2 ^ 64) h
      omega
  refine At2.walk hp hA wk551C ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the index's panic: dead
    have hw := hH.ids s w (hfound (of_decide_eq_true (hz.symm.trans hc.2.1)))
    exact absurd ((hidx hw).symm.trans hc.1) (by decide)
  · -- found
    have hsome := hfound (of_decide_eq_true (hz.symm.trans hc.2.1))
    have hw := hH.ids s w hsome
    have hpLe := hH.pLe
    have hoff : ∀ j, j < 130 → gOf σHt (c551.envAt k g st.data) j = g j := fun j hj ↦
      gOf_below (n := 130) (by decide) hj
    have h130 : gOf σHt (c551.envAt k g st.data) 130 = BitVec.ofNat 64 w :=
      (gOf_at (x := .load 13 16 4) rfl).trans l16
    have h162 : gOf σHt (c551.envAt k g st.data) 162 = BitVec.ofNat 64 w :=
      (gOf_at (x := .load 13 16 4) rfl).trans l16
    have h131 : gOf σHt (c551.envAt k g st.data) 131 = Xp.1 + BitVec.ofNat 64 (8 * w) := by
      refine (gOf_at (x := .bin .add .W64 (.var 60) (.bin .mul .W64 (.load 13 16 4) (.lit 8))) rfl).trans ?_
      show BinOp.apply .add .W64 (g 60) (BinOp.apply .mul .W64 ((c551.envAt k g st.data).load 13 16 4)
        (BitVec.ofNat 64 8)) = _
      rw [l16, hG.mt.pr.gh.keep 60 (by decide), hH.p1]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [mul_ofNat]
    have h132 : gOf σHt (c551.envAt k g st.data) 132 = Xi.1 + BitVec.ofNat 64 (4 * j) := by
      refine (gOf_at (x := .bin .add .W64 (.var 72) (.bin .mul .W64 (.var 74) (.lit 4))) rfl).trans ?_
      show BinOp.apply .add .W64 (g 72) (BinOp.apply .mul .W64 (g 74) (BitVec.ofNat 64 4)) = _
      rw [hG.mt.pr.gh.keep 72 (by decide), hG.mt.pr.gh.keep 74 (by decide), hH.i1, hH.len]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [mul_ofNat]
    have h60 : gOf σHt (c551.envAt k g st.data) 60 = Xp.1 :=
      ((hoff 60 (by decide)).trans (hG.mt.pr.gh.keep 60 (by decide))).trans hH.p1
    have h72 : gOf σHt (c551.envAt k g st.data) 72 = Xi.1 :=
      ((hoff 72 (by decide)).trans (hG.mt.pr.gh.keep 72 (by decide))).trans hH.i1
    have h74 : gOf σHt (c551.envAt k g st.data) 74 = BitVec.ofNat 64 j :=
      ((hoff 74 (by decide)).trans (hG.mt.pr.gh.keep 74 (by decide))).trans hH.len
    have hB := edge_D he (A := c551) (B := c586) (mA := [(124, 16), (128, 24)]) (mB := [(131, 8), (132, 4)]) rfl rfl
      rfl rfl rfl rfl (σ := σHt) (by decide) k0 hA hP hM hm hpc
      (fun hQ _ ↦ by
        obtain ⟨σ', hrt⟩ := hQ.rt
        obtain ⟨a1, a2, a3, -⟩ := slot_heap hrt hH.pB (o := 8 * w) (n := 8) (by omega) (by decide)
        obtain ⟨c1, c2, c3, -⟩ := slot_heap hrt hH.iB (o := 4 * j) (n := 4) hH.iLe (by decide)
        have hap := blocks_apart hrt hH.pB hH.iB hH.ne
        have hap1 := apart_sub hap (hrt.handed _ hH.pB).2.1 (o := 8 * w) (k := 8) (by decide) (by omega)
        have hap2 := apart_sub (Apart.symm' hap1) (hrt.handed _ hH.iB).2.1 (o := 4 * j) (k := 4) (by decide) hH.iLe
        rw [← h131] at a1 a2 a3 hap2
        rw [← h132] at c1 c2 c3 hap2
        exact fresh_twoW he hl (A := c551) (mA := [(124, 16), (128, 24)]) rfl rfl hA (w1 := 131) (n1 := 8) (w2 := 132)
          (n2 := 4) rfl rfl (rs2_gOf (by decide)) (by decide) (by decide) (Apart.symm' hap2) ⟨a1, a2, a3⟩ ⟨c1, c2, c3⟩)
      (fun q hq ↦ by
        generalize gOf σHt (c551.envAt k g st.data) = g' at h60 h72 h74 h130 h131 h132 ⊢
        simp only [c586, both, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · refine Eq.trans ?_ (BitVec.add_zero _).symm
          show BinOp.apply .add .W64 (g' 60) (BinOp.apply .mul .W64 (g' 130) (BitVec.ofNat 64 8)) = g' 131
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [h60, h130, h131, mul_ofNat]
        · refine Eq.trans ?_ (BitVec.add_zero _).symm
          show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g' 130) (BitVec.ofNat 64 8)) (g' 60) = g' 131
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [h60, h130, h131, mul_ofNat, BitVec.add_comm]
        · refine Eq.trans ?_ (BitVec.add_zero _).symm
          show BinOp.apply .add .W64 (g' 72) (BinOp.apply .mul .W64 (g' 74) (BitVec.ofNat 64 4)) = g' 132
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [h72, h74, h132, mul_ofNat]
        · refine Eq.trans ?_ (BitVec.add_zero _).symm
          show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g' 74) (BitVec.ofNat 64 4)) (g' 72) = g' 132
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [h72, h74, h132, mul_ofNat, BitVec.add_comm])
    refine .done _ (.inr ⟨w, _, hsome, ?_, hB⟩)
    generalize gOf σHt (c551.envAt k g st.data) = g' at hoff h130 h162 h131 h132 ⊢
    exact
      { pr :=
          { gh :=
              { keep := fun j hj ↦ (hoff j (by omega)).trans (hG.mt.pr.gh.keep j hj)
                fin := (hoff 120 (by decide)).trans hG.mt.pr.gh.fin
                ent := (hoff 73 (by decide)).trans hG.mt.pr.gh.ent
                len := (hoff 94 (by decide)).trans hG.mt.pr.gh.len
                ptr := (hoff 96 (by decide)).trans hG.mt.pr.gh.ptr }
            ctrl := (hoff 62 (by decide)).trans hG.mt.pr.ctrl
            mask := (hoff 63 (by decide)).trans hG.mt.pr.mask
            hash := (hoff 99 (by decide)).trans hG.mt.pr.hash
            pos := by
              rw [hoff 97 (by decide), hoff 63 (by decide)]
              exact hG.mt.pr.pos
            stride := (hoff 98 (by decide)).trans hG.mt.pr.stride
            next := (hoff 121 (by decide)).trans hG.mt.pr.next
            cnt := (hoff 123 (by decide)).trans hG.mt.pr.cnt }
        id := h130
        id' := h162
        pop := h131
        slot := h132 }
  · exact .done _ (.inl (else_match he hl bkt551 hM hT hG.mt (hG.drop hL (hkey hc.2.1)) hA hP k1 hm hc.1 hpc))
  · exact .done _ (.inl (else_miss he bkt551 hM hT hG.mt hS (left_none hG.mt (hG.drop hL (hkey hc.2.2.1)) hc.2.1)
      hA hP k2 hm hc.1 hpc))
  · exact .done _ (.inl (else_group he hl bkt551 hM hT hG.mt hS (left_none hG.mt (hG.drop hL (hkey hc.2.2.1)) hc.2.1)
      hA hP k3 hm hc.1 hpc))

#guard_axioms c551_step

end

end ProverX64V3Clmul.Execute.ExecOnce
