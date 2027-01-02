module

public import ProverX64V3Clmul.Whir.LigeroOpen.LevelEdges
public import ProverX64V3Clmul.Whir.LigeroOpen.LevelFacts
public import ProverX64V3Clmul.Whir.LigeroOpen.Search
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`, the loop over the tree's levels: the known nodes change, what holds

`a` nodes are read and `w` kept. `FE`: these counts in their registers; `F832`, `F834`: the search for the first two siblings; `F850` to `F869`: the loop that drops the siblings. `F898`: `w` nodes are left; `F918`, `F944`, `F954`: the
first `i` of them are halved; `F676`: all are. `pushed`, `halved`: the blocks after a write; `readO`: a number that is read.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open (Has)
open ProverAsm.Commit.X64.Rows (setAt)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- The first `i` numbers halved. -/
def hvd (G : Nat → Nat) (i j : Nat) : Nat := if j < i then G j >>> 1 else G j

section
variable [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (l K : Nat) (os : List Obj)

structure F832 (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FD v ob gp gc lp qb tp tc ts l K os g d where
  g61 : g 61 = BitVec.ofNat 64 j
  g63 : g 63 = BitVec.ofNat 64 (K - 2)
  hj : j + 2 ≤ K
structure F834 (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F832 v ob gp gc lp qb tp tc ts l K os j g d where
  lt : j + 2 < K
  g70 : g 70 = at8 qb (j + 1)

/-- `a` nodes are read and `w` kept. -/
structure FE (a w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FD v ob gp gc lp qb tp tc ts l K os g d where
  g61 : g 61 = BitVec.ofNat 64 a
  g62 : g 62 = BitVec.ofNat 64 w
  h0 : 0 < w
  hw : w < a + 1
structure F845 (a w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FE v ob gp gc lp qb tp tc ts l K os a w g d where
  lt : w < a
  ha : a < K
structure F873 (a w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F845 v ob gp gc lp qb tp tc ts l K os a w g d where
  g70 : g 70 = at8 qb (w - 1)
  g71 : g 71 = at8 qb a
structure F850 (a w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F873 v ob gp gc lp qb tp tc ts l K os a w g d where
  g63 : g 63 = BitVec.ofNat 64 (a + 1)
  odd : (K - a) % 2 = 1
structure F860 (a w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FE v ob gp gc lp qb tp tc ts l K os a w g d where
  lt : w < a
  ha : a ≤ K
  even : (K - a) % 2 = 0
  g63 : g 63 = BitVec.ofNat 64 a ∨ (g 63 = BitVec.ofNat 64 (a + 1) ∧ a < K)
/-- The first of two nodes is done. -/
structure F881 (a w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FE v ob gp gc lp qb tp tc ts l K os a w g d where
  ha : a + 1 < K
  g70 : g 70 = at8 qb (w - 1)
  g71 : g 71 = at8 qb (a + 1)
structure F869 (a w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FD v ob gp gc lp qb tp tc ts l K os g d where
  g61 : g 61 = BitVec.ofNat 64 a
  g62 : g 62 = BitVec.ofNat 64 w
  h0 : 0 < w
  hw : w < a + 2
  ha : a + 2 ≤ K

/-- **`w` nodes are left.** -/
structure F676 (w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Ld v ob gp gc lp qb tp tc ts l os g d where
  g61 : g 61 = BitVec.ofNat 64 w
  h0 : 0 < w
  hw : w ≤ K
structure F898 (w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F676 v ob gp gc lp qb tp tc ts l K os w g d where
  g62 : g 62 = at8 qb w
structure F954 (w i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F898 v ob gp gc lp qb tp tc ts l K os w g d where
  g65 : g 65 = at8 qb i
  hi : i < w
/-- `i` nodes are halved, and of `e` whole groups of `c` some are left. -/
structure F918 (c w i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F898 v ob gp gc lp qb tp tc ts l K os w g d where
  g63 : g 63 = BitVec.ofNat 64 w
  g64 : g 64 = BitVec.ofNat 64 (c * (w / c))
  g65 : g 65 = at8 qb (c * (w / c))
  g66 : g 66 = BitVec.ofNat 64 i
  g70 : g 70 = at8 qb i
  hi : i + c ≤ c * (w / c)
  hc : i % c = 0

end

end

public section

section
variable [Kraken.Labels] {x : Fx} {v : Vw} {ob gp lp qb tp : BitVec 64} {gc tc l K : Nat} {ts : List (BitVec 64 × List UInt8)} {G G' : Nat → Nat} {g : Nat → BitVec 64} {d : MachineData}

/-- Fewer numbers of the block. -/
theorem kn_less {w : Nat} (h : Blk (osLev v ob gp gc lp (v.kn qb K G) tp tc ts) d.dmem) (hw : w ≤ K) (he : ∀ j < w, G' j = G j) : Blk (osLev v ob gp gc lp (v.kn qb w G') tp tc ts) d.dmem := by
  refine ⟨?_, fun o ho ↦ ?_⟩
  · have := h.nd
    simpa [osLev, osR, blks, Vw.kn, Obj.nums] using this
  · simp only [osLev, osR, List.mem_cons, List.mem_append] at ho
    rcases ho with rfl | ho | rfl | ho
    · exact h.all _ (by simp [osLev])
    · exact h.all _ (by simp [osLev, osR, ho])
    · obtain ⟨h1, h2⟩ := h.all _ (kn_mem (G := G) (K := K))
      exact ⟨Nat.le_trans (Nat.mul_le_mul_left 8 hw) h1, fun j hj ↦ (h2 j (by omega)).trans (he j hj).symm⟩
    · exact h.all _ (by simp only [osLev, osR, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr ho)))

end

section
variable [Host] {x : Fx} {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState} {v : Vw} {ob gp lp qb tp : BitVec 64} {gc tc l K : Nat}
  {ts : List (BitVec 64 × List UInt8)} {G : Nat → Nat} {d : MachineData}

omit [Host] in
theorem blks_kn {K' : Nat} {G' : Nat → Nat} : blks (osLev v ob gp gc lp (v.kn qb K G) tp tc ts) = blks (osLev v ob gp gc lp (v.kn qb K' G') tp tc ts) := by
  simp [osLev, osR, blks, Vw.kn, Obj.nums]

/-- **A walk's leaf at the cut `B`** where the known nodes' block holds other numbers. -/
theorem HAt.toK {B : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop} {K' : Nat} {G' : Nat → Nat} (h : HAt x k A (blks (osLev v ob gp gc lp (v.kn qb K G) tp tc ts)) P g st) (hx : Ok x)
    (hG : Good x k B (blks (osLev v ob gp gc lp (v.kn qb K' G') tp tc ts)) P') {F : Nat} (hF : x.F = F) {cs : List (SBool × Bool)} (hl : (⟨cs, S, .at B.i⟩ : Leaf).Holds (A.envAt k g st.data) k st1) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeC F σ A B S lim = true)
    (hP : Same x (blks (osLev v ob gp gc lp (v.kn qb K G) tp tc ts)) st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) lim) → P' (gOf σ (A.envAt k g st.data)) st1.data) :
    HAt x k B (blks (osLev v ob gp gc lp (v.kn qb K' G') tp tc ts)) P' (gOf σ (A.envAt k g st.data)) st1 := by
  rw [← blks_kn (K := K) (G := G)] at hG ⊢
  exact h.to hx hG hF hl hok fun _ hs ↦ hP hs

/-- **A number that a leaf read**, `o` numbers into a region. -/
theorem readO {n r sz i o : Nat} {b p : BitVec 64} (hb : (A.regions g)[r]? = some (b, sz)) (hj : b = at8 p i) (h : Has n G p st.data) (hin : i + o < n) :
    (Sym.load r (8 * o) 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (G (i + o)) := by
  rw [← h _ hin]
  refine (load_reg hb).trans ?_
  rw [hj, shift_add, ← Nat.mul_add]

local notation "Os" => osLev v ob gp gc lp (v.kn qb K G) tp tc ts

/-- **The known nodes' block after a write** of `c` numbers from `w` on, at `q` in the region `r`. -/
theorem wrote {w c r lo sz i : Nat} {G' : Nat → Nat} (hv : Ok' x v) (h : HAt x k A (blks Os) P g st) (hb : Blk Os st.data.dmem) (hm : Match (A.envAt k g st.data) S st1.data)
    (hs : Same x (blks Os) st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) [(r, 8 * lo, 8 * (lo + c))])) (hr : (A.regions g)[r]? = some (g i, 8 * sz)) {u : Nat} (hu : g i = at8 qb u) (hw : w = u + lo) (hlo : lo + c ≤ sz) (hsz : u + sz ≤ K)
    (h0 : 0 < sz) {F : Nat → Sym} (hf : ∀ j < c, ∀ t < 8, findWrite r (8 * (lo + j) + t) S.mem = some (F j, t)) (hF : ∀ j < c, (F j).eval (A.envAt k g st.data) = BitVec.ofNat 64 (G' (w + j)) ∧ G' (w + j) < 2 ^ 64)
    (he : ∀ j < K, ¬(w ≤ j ∧ j < w + c) → G' j = G j) : Blk (osLev v ob gp gc lp (v.kn qb K G') tp tc ts) st1.data.dmem := by
  subst hw
  obtain ⟨z1, z2, z3, z4⟩ := kn_size hv h.hp hb kn_mem
  have mk : (v.kn qb K G) ∈ Os := kn_mem
  have hpt : Part (v.kn qb K G).b (g i) (8 * sz) := ⟨8 * u, hu, by show _ ≤ 8 * v.nq; omega, by omega⟩
  refine Blk.mid (as := listO tp tc ts :: toksO ts) (o := v.kn qb K G) (o' := v.kn qb K G') (bs := v.locs lp ++ osG v ob gp gc) hb hs rfl
    (fun y hy ↦ offW h.hp ((blks_perm (os := (listO tp tc ts :: toksO ts) ++ v.kn qb K G :: (v.locs lp ++ osG v ob gp gc)) List.perm_middle _).mpr (mem_blks (List.mem_cons_of_mem _ hy))) (mem_blks mk)
      (Blk.mid_ne (as := listO tp tc ts :: toksO ts) hb hy) hr hpt (by omega)) ⟨by show 8 * K ≤ 8 * v.nq; omega, ?_⟩
  refine Has.upd (d := st.data) (d' := st1.data) (b := qb) (n := K) (F' := G') (w := u + lo) (k := c) (W := InLim (A.envAt k g st.data) [(r, 8 * lo, 8 * (lo + c))]) (by unfold NoWrap; omega) (by omega)
    (fun i hi hn ↦ hs _ (.inr (.inr ⟨_, mem_blks mk, inRange_lt (a := qb) (by show i < 8 * v.nq; omega)⟩)) hn) (fun q hq ↦ ?_) (fun j hj hn ↦ by rw [he j hj hn]; exact z4 j hj) fun j hj ↦ ?_
  · obtain ⟨i', h1, h2, rfl⟩ := Open.inLim_win hq hr (by unfold NoWrap; rw [hu, toNat_add_ofNat _ _ (by omega)]; omega) (by omega)
    exact ⟨i' - 8 * lo, by omega, by rw [hu, shift_add, show 8 * u + i' = 8 * (u + lo) + (i' - 8 * lo) by omega]⟩
  · have := (HAt.wroteW hm hr (o := 8 * (lo + j)) (by omega) (hf j hj)).2
    rw [(hF j hj).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hF j hj).2, hu, shift_add] at this
    rw [← this, show 8 * (u + lo + j) = 8 * u + 8 * (lo + j) by omega]

variable (hv : Ok' x v)
include hv

theorem F817.good (h2 : 2 ≤ K) : Good x k c817 (blks Os) (FD v ob gp gc lp qb tp tc ts l K Os) := fun g _ h hp ↦
  ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 38) 16; rw [h.g38]; have := kn_bl (i := 0) h.blk kn_mem (n := 2) h2 (by decide); rwa [← at8_zero] at this, trivial⟩ trivial .nil trivial, aliasOk ⟨alias0 rfl, trivial⟩⟩

theorem F834.good {j : Nat} : Good x k c834 (blks Os) (F834 v ob gp gc lp qb tp tc ts l K Os j) := fun g _ h hp ↦
  ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 70) 16; rw [h.g70]; exact kn_bl h.blk kn_mem (n := 2) (by have := h.lt; omega) (by decide), trivial⟩ trivial .nil trivial,
    aliasOk ⟨al rfl (gp8 h.g38 (gv h.g61)) h.g70 (by push_cast; omega), trivial⟩⟩

/-- The two regions of a step that drops a sibling. -/
theorem two_good {a w : Nat} (hb : Blk Os d.dmem) (hp : Hp x (blks Os) d) (h0 : 0 < w) (hwa : w < a) (ha : a < K) (g70 : g 70 = at8 qb (w - 1)) (g71 : g 71 = at8 qb a) :
    Bl (blks Os) (g 71) 8 ∧ Bl (blks Os) (g 70) 16 ∧ Apart (g 70) 16 (g 71) 8 := by
  have hK := (hb.all _ (kn_mem (G := G) (K := K))).1
  have hK : 8 * K ≤ 8 * v.nq := hK
  refine ⟨by rw [g71]; exact kn_bl hb kn_mem (n := 1) ha (by decide), by rw [g70]; exact kn_bl hb kn_mem (n := 2) (by omega) (by decide), ?_⟩
  rw [g70, g71]
  exact Part.apart (c := (qb, 8 * v.nq)) (hp.noWrap (mem_blks (kn_mem (G := G) (K := K)))) (by show _ ≤ 8 * v.nq; omega) (by show _ ≤ 8 * v.nq; omega) (by omega) (by decide) (by decide)

theorem F873.good {a w : Nat} : Good x k c873 (blks Os) (F873 v ob gp gc lp qb tp tc ts l K Os a w) := fun g _ h hp ↦ by
  have h0 := h.h0
  obtain ⟨b1, b2, b3⟩ := two_good hv h.blk hp h.h0 h.lt h.ha h.g70 h.g71
  exact ⟨h.toGh.regs hv hp trivial ⟨b1, trivial⟩ ⟨.inr b2, trivial⟩ (List.pairwise_singleton _ _) ⟨⟨b3, trivial⟩, trivial⟩,
    aliasOk ⟨aliasE rfl h.g71 (gp8 h.g38 (gv h.g61)), al rfl (gp8 h.g38 (gv h.g62)) h.g70 (by push_cast; omega), trivial⟩⟩

theorem F850.good {a w : Nat} : Good x k c850 (blks Os) (F850 v ob gp gc lp qb tp tc ts l K Os a w) := fun g _ h hp ↦ by
  have h0 := h.h0
  obtain ⟨b1, b2, b3⟩ := two_good hv h.blk hp h.h0 h.lt h.ha h.g70 h.g71
  exact ⟨h.toGh.regs hv hp trivial ⟨b1, trivial⟩ ⟨.inr b2, trivial⟩ (List.pairwise_singleton _ _) ⟨⟨b3, trivial⟩, trivial⟩,
    aliasOk ⟨aliasE rfl h.g71 (gp8 h.g38 (gv h.g61)), al rfl (gp8 h.g38 (gv h.g62)) h.g70 (by push_cast; omega), trivial⟩⟩

theorem F881.good {a w : Nat} : Good x k c881 (blks Os) (F881 v ob gp gc lp qb tp tc ts l K Os a w) := fun g _ h hp ↦ by
  have h0 := h.h0
  obtain ⟨b1, b2, b3⟩ := two_good hv h.blk hp h.h0 h.hw h.ha h.g70 h.g71
  exact ⟨h.toGh.regs hv hp trivial ⟨b1, trivial⟩ ⟨.inr b2, trivial⟩ (List.pairwise_singleton _ _) ⟨⟨b3, trivial⟩, trivial⟩,
    aliasOk ⟨al rfl (gp8 h.g38 (gv h.g61)) h.g71 (by push_cast; omega), al rfl (gp8 h.g38 (gv h.g62)) h.g70 (by push_cast; omega), trivial⟩⟩

theorem F918.good {w i : Nat} : Good x k c918 (blks Os) (F918 v ob gp gc lp qb tp tc ts l K Os 16 w i) := fun g _ h hp ↦ by
  have := h.hi; have := h.hw
  exact ⟨h.toGh.regs hv hp trivial trivial ⟨.inr (by show Bl _ (g 70) 128; rw [h.g70]; exact kn_bl h.blk kn_mem (n := 16) (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩,
    aliasOk ⟨aliasE rfl h.g70 (gp8 h.g38 (gv h.g66)), trivial⟩⟩

theorem F944.good {w i : Nat} : Good x k c944 (blks Os) (F918 v ob gp gc lp qb tp tc ts l K Os 4 w i) := fun g _ h hp ↦ by
  have := h.hi; have := h.hw
  exact ⟨h.toGh.regs hv hp trivial trivial ⟨.inr (by show Bl _ (g 70) 32; rw [h.g70]; exact kn_bl h.blk kn_mem (n := 4) (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩,
    aliasOk ⟨aliasE rfl h.g70 (gp8 h.g38 (gv h.g66)), trivial⟩⟩

theorem F954.good {w i : Nat} : Good x k c954 (blks Os) (F954 v ob gp gc lp qb tp tc ts l K Os w i) := fun g _ h hp ↦ by
  have := h.hi; have := h.hw
  exact ⟨h.toGh.regs hv hp trivial trivial ⟨.inr (by show Bl _ (g 65) 8; rw [h.g65]; exact kn_bl h.blk kn_mem (n := 1) (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨alias0 rfl, trivial⟩⟩

end

end

end ProverX64V3Clmul.Whir.LigeroOpen
