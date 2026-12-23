module

public import ProverAsm.Bus.X64.Products.RL.CD.WalksC

/-!
# `gkr::prove_products_with`: `RL`'s part c, its steps

From part c's entry `c0` to the counts halved (`h721`), and from `h721` and the allocations (`pm0`,
`pm1`, `pm2`) to the next `free`, tree or part d: `rl_walkR` over `WalksC`'s walks, `PR` carried
with the blocks part c holds (`xcAt`: `Owns` of `cBlocks`, each tree's groups' block by where it is,
`kd`), checked by `cOk`; at part d's entry they are part e's (`XE`).
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith
open ProverAsm.Bus.X64.Products.RL.E (vrB grpE seB treeE eBlocks XE glKeep vrB_carry seB_carry
  lookup_none_of_all)

set_option Elab.async false

@[expose] public section

/-! ## The conditions' values -/

section
variable [Kraken.Labels]

/-- A count no more than `szBnd`: its groups' bytes `1536` a group, no overflow. -/
theorem szS_eval (env : Env) (c : Sym) (h : (c.eval env).toNat ≤ szBnd) :
    ((szS c).eval env).toNat = 1536 * (c.eval env).toNat := by
  simp only [szS, Sym.eval, BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq]
  generalize c.eval env = x at h ⊢
  have h9 : (BitVec.setWidth 8 (9#64)).toNat &&& 63 = 9 := by decide
  rw [h9, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft]
  unfold szBnd at h
  have e : x.toNat <<< 9 = x.toNat * 512 := Nat.shiftLeft_eq _ _
  have h1 : x.toNat * 512 % 2 ^ 64 = x.toNat * 512 := Nat.mod_eq_of_lt (by omega)
  have h2 : (2#64).toNat = 2 := rfl
  rw [e, h1, h2]
  have h3 : x.toNat * 512 * 2 % 2 ^ 64 = x.toNat * 512 * 2 := Nat.mod_eq_of_lt (by omega)
  rw [h3, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bndS_eval {env : Env} {c : Sym} (h : (bndS c).eval env = false) : (c.eval env).toNat ≤ szBnd := by
  simp only [bndS, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq, BitVec.ult, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [BitVec.toNat_ofNat] at h; unfold szBnd at *; omega
  · rw [h, BitVec.toNat_ofNat]; unfold szBnd; omega

theorem kept_eval {env : Env} {a c : Sym} (h : (SBool.not (.cmp .ult .W64 a c)).eval env = true) :
    (c.eval env).toNat ≤ (a.eval env).toNat := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, Bool.not_eq_true', BitVec.ult,
    decide_eq_false_iff_not] at h
  omega

theorem zS_eval {env : Env} {s : Sym} {b : Bool} (h : (zS s).eval env = b) : (s.eval env = 0) = (b = true) := by
  simp only [zS, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq,
    BitVec.and_self] at h
  subst h
  simp

theorem eaxS_eval {env : Env} (h : eaxS.eval env = false) : (env.vars 1230).setWidth 32 = 0 := by
  simp only [eaxS, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, ext, low, Width.bits, Bool.not_eq_false',
    BitVec.and_self, beq_iff_eq] at h
  rw [BitVec.setWidth_setWidth_of_le _ (by decide)] at h
  exact h

/-- A count whose bytes are `0`, with no overflow, is `0`. -/
theorem zero_of_sz {env : Env} {c : Sym} (hz : (zS (szS c)).eval env = true) (hb : (bndS c).eval env = false) :
    c.eval env = 0 := by
  have h1 := szS_eval env c (bndS_eval hb)
  have h0 : (szS c).eval env = 0 := by simpa using zS_eval hz
  rw [h0] at h1
  exact BitVec.eq_of_toNat_eq (by simp at h1 ⊢; omega)

end

/-! ## The blocks part c holds -/

/-- Tree `t`'s groups' blocks part c holds, by where they are (`GK`), `n` its groups once done: its
old block (`old`), none once freed (`freed`), the new one on `posix_memalign`'s success (EAX, ghost
1230; at 1231, its count's groups; `alloc`), part d's (`grpE`, `done`). -/
def slot (g : Nat → BitVec 64) (n : Nat) : GK → Nat → List (BitVec 64 × Nat)
  | .old, t => vblk 1536 (stG g t 7) (stG g t 8)
  | .freed, _ => []
  | .alloc, t => if (g 1230).setWidth 32 = 0 then [(g 1231, 1536 * (g (1205 + 10 * t)).toNat)] else []
  | .done, t => grpE g n t

/-- Tree `t`'s blocks at part c's cut `i`: its values' and runs', its groups' (`slot`). -/
def treeC (i : Nat) (g : Nat → BitVec 64) (cap : Nat → Nat) (t : Nat) : List (BitVec 64 × Nat) :=
  vrB g t ++ slot g (cap t) (kd i t) t

/-- **The blocks part c holds at its cut `i`**: the trees' (`treeC`), the `SplitEq`'s tables'. -/
def cBlocks (i : Nat) (g : Nat → BitVec 64) (cap : Nat → Nat) : List (BitVec 64 × Nat) :=
  treeC i g cap 0 ++ treeC i g cap 1 ++ treeC i g cap 2 ++ seB g

/-- **Part c's facts at its cut `i`** (by directive): it holds (`Owns`) `cBlocks`, the trees done
there with groups' blocks of capacities `cap` no less than their counts; at a `free` of a tree's
groups' old block (`cfCut`) its capacity not `0`; each tree's runs within their capacity
(`RunsFit`), and past the entry the descriptors' runs its state's (`DescRuns`). -/
def xcAt (T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (i : Nat) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ cap : Nat → Nat, (∀ t < doneIdx i, (g (1205 + 10 * t)).toNat ≤ cap t) ∧
    Owns bk T sc (cBlocks i g cap) σ d.dmem) ∧
  (cfCut i = true → stG g (doneIdx i) 7 ≠ 0) ∧ RunsFit g ∧ (i ≠ 6253 → DescRuns g)

/-- At part c's entry every tree holds its old groups' block: `liveBlocks`. -/
theorem cBlocks_c0 (g : Nat → BitVec 64) (cap : Nat → Nat) : cBlocks c0.i g cap = liveBlocks g := by
  have h0 : kd c0.i 0 = .old := by decide
  have h1 : kd c0.i 1 = .old := by decide
  have h2 : kd c0.i 2 = .old := by decide
  simp [cBlocks, treeC, h0, h1, h2, slot, vrB, seB, liveBlocks, List.finRange_succ]

/-- At part d's entry every tree is done: part e's blocks (`eBlocks`). -/
theorem cBlocks_d0 (g : Nat → BitVec 64) (cap : Nat → Nat) : cBlocks d0.i g cap = eBlocks g cap := by
  have h0 : kd d0.i 0 = .done := by decide
  have h1 : kd d0.i 1 = .done := by decide
  have h2 : kd d0.i 2 = .done := by decide
  simp only [cBlocks, treeC, h0, h1, h2, slot, eBlocks, treeE]

/-- **Part c's facts at its entry `c0`** from part a's: the trees' and the `SplitEq`'s blocks held
(`Owns` of `liveBlocks`, `owns_liveBlocks`), and part b's runs within their capacity. -/
theorem xcAt_c0 {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} (h : Owns bk T sc (liveBlocks g) σ d.dmem) (hrf : RunsFit g) :
    xcAt T sc bk c0.i σ g d :=
  ⟨⟨fun _ => 0, fun t ht => absurd ht (by rw [show doneIdx c0.i = 0 from rfl]; exact Nat.not_lt_zero _),
    by rw [cBlocks_c0]; exact h⟩, fun h => absurd h (by decide), hrf, fun h => absurd rfl h⟩

/-- The trees' and the `SplitEq`'s blocks across a change of ghosts that keeps `rlKeep`'s. -/
theorem liveBlocks_carry {g g' : Nat → BitVec 64} (hg : ∀ j, rlKeep j = true → g' j = g j) :
    liveBlocks g' = liveBlocks g := by
  have e : ∀ j, (1000 ≤ j ∧ j < 1013) ∨ (1700 ≤ j ∧ j < 1730) → g' j = g j := fun j hj => hg j (by
    simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)
  have hs : ∀ (t : Fin 3) i, i < 10 → stG g' t.val i = stG g t.val i := fun t i hi =>
    e _ (.inr (by have := t.isLt; omega))
  unfold liveBlocks
  simp only [hs _ 0 (by omega), hs _ 1 (by omega), hs _ 3 (by omega), hs _ 4 (by omega),
    hs _ 7 (by omega), hs _ 8 (by omega), e 1000 (by omega), e 1002 (by omega), e 1004 (by omega),
    e 1009 (by omega), e 1010 (by omega), e 1012 (by omega)]

/-- **Part c's facts at part d's entry are part e's** (`XE`). -/
theorem xcAt_d0 {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} (h : xcAt T sc bk d0.i σ g d) : XE T sc bk σ g d := by
  obtain ⟨⟨cap, hcap, ho⟩, -⟩ := h
  exact ⟨cap, hcap, by rw [← cBlocks_d0]; exact ho⟩

/-- `cBlocks` across a change of ghosts that keeps `rlKeep`'s and `glKeep`'s, at a cut with no tree's
allocation pending. -/
theorem cBlocks_carry {i : Nat} {g g' : Nat → BitVec 64} {cap : Nat → Nat}
    (hg : ∀ j, rlKeep j = true → g' j = g j) (hgl : ∀ j, glKeep j = true → g' j = g j)
    (hna : ∀ t < 3, kd i t ≠ .alloc) : cBlocks i g' cap = cBlocks i g cap := by
  have ht : ∀ t < 3, treeC i g' cap t = treeC i g cap t := fun t ht => by
    unfold treeC
    rw [vrB_carry ht hg]
    congr 1
    have e : ∀ u, u < 10 → stG g' t u = stG g t u := fun u hu => hg _ (by
      simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)
    have e5 : g' (1205 + 10 * t) = g (1205 + 10 * t) := hgl _ (by
      simp only [glKeep, Bool.or_eq_true, beq_iff_eq]; omega)
    have e7 : g' (1207 + 10 * t) = g (1207 + 10 * t) := hgl _ (by
      simp only [glKeep, Bool.or_eq_true, beq_iff_eq]; omega)
    cases h : kd i t with
    | old => simp only [slot, e 7 (by omega), e 8 (by omega)]
    | freed => rfl
    | alloc => exact absurd h (hna t ht)
    | done => simp only [slot, grpE, e5, e7]
  unfold cBlocks
  rw [ht 0 (by decide), ht 1 (by decide), ht 2 (by decide), seB_carry hg]

/-! ## Along an edge -/

/-- What an edge does to tree `t`'s groups, from `kA` at `g` to `kB` at `g'` (`tOk`'s meaning). -/
def tH (kA kB : GK) (g g' : Nat → BitVec 64) (t : Nat) : Prop :=
  match kA, kB with
  | .done, .done => g' (1205 + 10 * t) = g (1205 + 10 * t) ∧ g' (1207 + 10 * t) = g (1207 + 10 * t)
  | .old, .old => True
  | .old, .freed => True
  | .old, .done => ((g' (1205 + 10 * t)).toNat ≤ (stG g t 7).toNat ∧ g' (1207 + 10 * t) = stG g t 8) ∨
      g' (1205 + 10 * t) = 0
  | .freed, .done => g' (1205 + 10 * t) = 0
  | .alloc, .done => (g' (1205 + 10 * t) = g (1205 + 10 * t) ∧ g' (1207 + 10 * t) = g 1231 ∧
      (g 1230).setWidth 32 = 0) ∨ g' (1205 + 10 * t) = 0
  | _, _ => False

theorem sv_none {σ : List (Nat × Sym)} {j : Nat} (h : (σ.lookup j).isNone = true) : sv σ j = .var j := by
  unfold sv; rw [Option.isNone_iff_eq_none.mp h]; rfl

/-- **`tOk`'s meaning** at the edge's ghosts (`gOf`), its conditions holding. -/
theorem tOk_sound [Kraken.Labels] {A B : Cut2} {σ : List (Nat × Sym)} {cs : List (SBool × Bool)} {t : Nat}
    (h : tOk A B σ cs t = true) {env : Env} (hc : CondsOk env cs) {g : Nat → BitVec 64}
    (hv : ∀ j, env.vars j = g j) : tH (kd A.i t) (kd B.i t) g (gOf σ env) t := by
  have hm : ∀ {p : SBool × Bool}, cs.contains p = true → p.1.eval env = p.2 := fun hp =>
    mem_of_allOf hc (List.contains_iff_mem.mp hp)
  have hz : cs.contains (zS (szS (sv σ (1205 + 10 * t))), true) = true ∧
      cs.contains (bndS (sv σ (1205 + 10 * t)), false) = true → gOf σ env (1205 + 10 * t) = 0 :=
    fun hz => zero_of_sz (hm hz.1) (hm hz.2)
  have hn : ∀ {j}, (σ.lookup j).isNone = true → gOf σ env j = g j := fun hj => by
    unfold gOf; rw [sv_none hj]; simp only [Sym.eval]; exact hv _
  have hs : ∀ {j u}, sv σ j = .var u → gOf σ env j = g u := fun hj => by
    unfold gOf; rw [hj]; simp only [Sym.eval]; exact hv _
  unfold tOk at h
  unfold tH
  generalize kd A.i t = kA at h ⊢
  generalize kd B.i t = kB at h ⊢
  cases kA <;> cases kB <;> simp only [Bool.false_eq_true] at h <;> (try trivial) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  · rcases h with ⟨hk, hb⟩ | hz'
    · refine .inl ⟨?_, ?_⟩
      · have := kept_eval (hm hk)
        simp only [Sym.eval, hv] at this
        rw [stG, show 1700 + 10 * t + 7 = 1707 + 10 * t by omega]
        exact this
      · rw [hs hb, stG, show 1700 + 10 * t + 8 = 1708 + 10 * t by omega]
    · exact .inr (hz hz')
  · exact hz h
  · rcases h with ⟨⟨h1, hb⟩, he⟩ | hz'
    · refine .inl ⟨hn h1, hs hb, ?_⟩
      have := eaxS_eval (hm he)
      rwa [hv] at this
    · exact .inr (hz hz')
  · exact ⟨hn h.1, hn h.2⟩

/-- Tree `t`'s groups along an edge (`tH`): a capacity for it once done, its blocks after the edge
among those before. -/
theorem slot_step {kA kB : GK} {g g' : Nat → BitVec 64} {t n : Nat} (ht : t < 3)
    (hg : ∀ j, rlKeep j = true → g' j = g j) (h : tH kA kB g g' t)
    (hn : kA = .done → (g (1205 + 10 * t)).toNat ≤ n) :
    ∃ n', (kB = .done → (g' (1205 + 10 * t)).toNat ≤ n') ∧ (slot g' n' kB t).Sublist (slot g n kA t) := by
  have e : ∀ u, u < 10 → stG g' t u = stG g t u := fun u hu => hg _ (by
    simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)
  have z : g' (1205 + 10 * t) = 0 → ∀ n', (slot g' n' .done t) = [] := fun h0 _ => by
    simp [slot, grpE, h0]
  cases kA <;> cases kB <;> simp only [tH] at h
  · refine ⟨0, (fun h => by cases h), ?_⟩
    simp only [slot, e 7 (by omega), e 8 (by omega)]
    exact .refl _
  · exact ⟨0, (fun h => by cases h), List.nil_sublist _⟩
  · rcases h with ⟨hle, hb⟩ | h0
    · refine ⟨(stG g t 7).toNat, fun _ => hle, ?_⟩
      by_cases hc : g' (1205 + 10 * t) = 0
      · rw [z hc]; exact List.nil_sublist _
      · have h7 : stG g t 7 ≠ 0 := fun h7 => hc (BitVec.eq_of_toNat_eq (by rw [h7] at hle; simp at hle ⊢; omega))
        simp only [slot, grpE, vblk]
        simp only [hc, h7, hb, ↓reduceIte]
        exact .refl _
    · exact ⟨0, fun _ => by rw [h0]; simp, by rw [z h0]; exact List.nil_sublist _⟩
  · exact ⟨0, fun _ => by rw [h]; simp, by rw [z h]; exact List.nil_sublist _⟩
  · rcases h with ⟨hc, hb, he⟩ | h0
    · refine ⟨(g (1205 + 10 * t)).toNat, fun _ => by rw [hc], ?_⟩
      by_cases h0 : g' (1205 + 10 * t) = 0
      · rw [z h0]; exact List.nil_sublist _
      · simp only [slot, grpE]
        simp only [h0, hb, he, ↓reduceIte]
        exact .refl _
    · exact ⟨0, fun _ => by rw [h0]; simp, by rw [z h0]; exact List.nil_sublist _⟩
  · exact ⟨n, fun _ => by rw [h.1]; exact hn rfl, by simp only [slot, grpE, h.1, h.2]; exact .refl _⟩

/-- **`cBlocks` along an edge** from `A` to `B` (`tH` for each tree): capacities for the trees done
at `B`, its blocks among `A`'s. -/
theorem cBlocks_step {A B : Cut2} {g g' : Nat → BitVec 64} {cap : Nat → Nat}
    (hg : ∀ j, rlKeep j = true → g' j = g j) (ht : ∀ t < 3, tH (kd A.i t) (kd B.i t) g g' t)
    (hcap : ∀ t < doneIdx A.i, (g (1205 + 10 * t)).toNat ≤ cap t) :
    ∃ cap', (∀ t < doneIdx B.i, (g' (1205 + 10 * t)).toNat ≤ cap' t) ∧
      (cBlocks B.i g' cap').Sublist (cBlocks A.i g cap) := by
  have hs : ∀ t < 3, ∃ n', (kd B.i t = .done → (g' (1205 + 10 * t)).toNat ≤ n') ∧
      (slot g' n' (kd B.i t) t).Sublist (slot g (cap t) (kd A.i t) t) := fun t h3 =>
    slot_step h3 hg (ht t h3) fun hd => hcap t (kd_done.mp hd)
  obtain ⟨n0, h0, s0⟩ := hs 0 (by decide)
  obtain ⟨n1, h1, s1⟩ := hs 1 (by decide)
  obtain ⟨n2, h2, s2⟩ := hs 2 (by decide)
  have hlt : doneIdx B.i ≤ 3 := by unfold doneIdx; split <;> omega
  refine ⟨fun t => if t = 0 then n0 else if t = 1 then n1 else n2, fun t htB => ?_, ?_⟩
  · have hd := kd_done.mpr htB
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
    · exact h0 hd
    · exact h1 hd
    · exact h2 hd
  · unfold cBlocks treeC
    simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false,
      show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, vrB_carry (by decide : 0 < 3) hg,
      vrB_carry (by decide : 1 < 3) hg, vrB_carry (by decide : 2 < 3) hg, seB_carry hg]
    exact ((((List.Sublist.refl _).append s0).append ((List.Sublist.refl _).append s1)).append
      ((List.Sublist.refl _).append s2)).append (.refl _)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **`dsOk`'s meaning** at the edge's ghosts (`gOf`): the descriptors' runs their states', set
from part c's entry, else kept. -/
theorem dsOk_desc {A : Cut2} {σ : List (Nat × Sym)} (h : dsOk A σ = true) {g : Nat → BitVec 64}
    {d : MachineData} (hg : ∀ j, rlKeep j = true → gOf σ (A.envAt k g d) j = g j)
    (hd : A.i ≠ 6253 → DescRuns g) : DescRuns (gOf σ (A.envAt k g d)) := by
  unfold dsOk at h
  split at h
  · intro t ht
    have h' := List.all_eq_true.mp h t (List.mem_range.mpr ht)
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    have e : ∀ i, i < 10 → stG (gOf σ (A.envAt k g d)) t i = stG g t i := fun i hi => hg _ (by
      simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)
    have hs : ∀ {j u}, σ.lookup j = some (.var u) → gOf σ (A.envAt k g d) j = g u := fun hj => by
      unfold gOf sv; rw [hj]; rfl
    rw [e 4 (by omega), e 5 (by omega), hs h'.1, hs h'.2, stG, stG]
    exact ⟨by congr 1; omega, by congr 1; omega⟩
  · exact (hd ‹_›).carry hg fun j hj => gOf_keep (lookup_none_of_all h hj)

/-- **Part c's facts along an edge** of a walk `cOk` checks, from `A` to a cut `B` of `Bs`. -/
theorem xc_edge {bk : BitVec 64 × Nat → Prop} {A : Cut2} {Bs Cs : List Cut2} {lv : List Leaf}
    (hok : cOk A Bs Cs cdCallee (some lv) = true) {g : Nat → BitVec 64} {d : MachineData} {lf : Leaf}
    (hlf : lf ∈ lv) {B : Cut2} (hB : B ∈ Bs) (hst : lf.stop = .at B.i) (hc : CondsOk (A.envAt k g d) lf.conds)
    {σ : RtState} {d' : MachineData}
    (hg : ∀ j, rlKeep j = true → gOf (σOf [] A B lf.S) (A.envAt k g d) j = g j)
    (hcl : CellsKept T sc d.dmem d'.dmem) (hx : xcAt T sc bk A.i σ g d) :
    xcAt T sc bk B.i σ (gOf (σOf [] A B lf.S) (A.envAt k g d)) d' := by
  have h := List.all_eq_true.mp hok lf hlf
  simp only [hst] at h
  have h' := List.all_eq_true.mp h B hB
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h'
  obtain ⟨⟨htk, hcf⟩, hds⟩ := h'
  obtain ⟨⟨cap, hcap, ho⟩, -, hrf, hdr⟩ := hx
  obtain ⟨cap', hcap', hs⟩ := cBlocks_step hg (fun t ht => tOk_sound (htk t ht) hc fun _ => rfl) hcap
  refine ⟨⟨cap', hcap', (ho.sub hs).keep hcl fun _ h => h⟩, fun hB' => ?_, RunsFit.carryR hrf hg,
    fun _ => dsOk_desc hds hg hdr⟩
  have hm := mem_of_allOf hc (hcf.resolve_left (by simp [hB']))
  rw [stG, hg _ (by
    have := cfCut_lt hB'
    simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)]
  exact nzC_ne hm

/-- **A walk of part c** with no call (`walkR`, `cOk`): from a `Plain` cut with `PR` and its facts
(`xcAt`), at one of the `Plain` cuts `Bs` with theirs, or at a stop. -/
theorem xc_to (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} {Bs : List Cut2} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hok : walkR A Bs [] cdCallee [] cdPanics (some lv) = true) (hck : cOk A Bs [] cdCallee (some lv) = true) :
    Eventually (step1 Host.exe) (fun s => (∃ B ∈ Bs, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 B
      (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i) s) ∨ AtStop s) st :=
  rl_walkR hp hpre hS hAp hBs hA hw hok cdPanics_sites
    (X' := fun B => xcAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
    (fun _ hlf _ hB hst hc _ _ _ hg _ hcl hx => xc_edge hck hlf hB hst hc hg hcl hx) (fun _ _ h => .inr h)
    (fun B hB _ g' h => .done _ (.inl ⟨B, hB, g', h⟩)) (fun _ _ _ _ hC => absurd hC List.not_mem_nil)
    (fun _ _ _ hn => absurd hn List.not_mem_nil)

omit [Host] in
/-- A call of a walk `cOk` checks returning to `C` keeps `glKeep`'s ghosts, and a `posix_memalign`'s
is tree `doneIdx A.i`'s (`pmOk`). -/
theorem cOk_call {A : Cut2} {Bs Cs : List Cut2} {lv : List Leaf}
    (h : cOk A Bs Cs cdCallee (some lv) = true) {l : Leaf} (hl : l ∈ lv) {C : Cut2} (hC : C ∈ Cs)
    {lb : Label} (hs : l.stop = .call lb C.i) :
    (∀ j, cdKeep j = true → (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C l.S).lookup j = none ∧
      (exOf (cdCallee C).res (cdCallee C).resM).contains j = false) ∧
    (pmCut C.i = true → pmOk (doneIdx A.i) l = true) := by
  have h0 := List.all_eq_true.mp h l hl
  simp only [hs] at h0
  have h' := List.all_eq_true.mp h0 C hC
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  refine ⟨fun j hj => ⟨lookup_none_of_all h1 hj, Bool.eq_false_iff.mpr fun hc => ?_⟩,
    fun hp => h3.resolve_left (by simp [hp])⟩
  have := List.any_eq_true.mpr ⟨j, List.contains_iff_mem.mp hc, hj⟩
  rw [h2] at this
  cases this

omit [Host] in
/-- **`cBlocks` across a `free` of tree `t`'s old groups' block** (`old` at `i`, `freed` at `i'`, the
others alike): the block, then `i'`'s. -/
theorem cBlocks_free {i i' t : Nat} (ht : t < 3) (hk : ∀ u < 3, u ≠ t → kd i' u = kd i u)
    (ho : kd i t = .old) (hf : kd i' t = .freed) {g : Nat → BitVec 64} {cap : Nat → Nat}
    (h0 : stG g t 7 ≠ 0) :
    (cBlocks i g cap).Perm ((stG g t 8, 1536 * (stG g t 7).toNat) :: cBlocks i' g cap) := by
  have hv : slot g (cap t) .old t = [(stG g t 8, 1536 * (stG g t 7).toNat)] := by
    simp only [slot, vblk, h0, ↓reduceIte]
  have hfr : ∀ n u, slot g n .freed u = [] := fun _ _ => rfl
  rw [List.perm_iff_count]
  intro x
  interval_cases t
  · simp only [cBlocks, treeC, ho, hf, hk 1 (by decide) (by decide), hk 2 (by decide) (by decide), hv, hfr,
      List.count_append, List.count_cons, List.count_nil]
    omega
  · simp only [cBlocks, treeC, ho, hf, hk 0 (by decide) (by decide), hk 2 (by decide) (by decide), hv, hfr,
      List.count_append, List.count_cons, List.count_nil]
    omega
  · simp only [cBlocks, treeC, ho, hf, hk 0 (by decide) (by decide), hk 1 (by decide) (by decide), hv, hfr,
      List.count_append, List.count_cons, List.count_nil]
    omega

omit [Host] in
/-- **`cBlocks` across tree `t`'s allocation** (`freed` at `i`, `alloc` at `i'`, the others alike):
its `slot`, then `i`'s. -/
theorem cBlocks_alloc {i i' t : Nat} (ht : t < 3) (hk : ∀ u < 3, u ≠ t → kd i' u = kd i u)
    (hf : kd i t = .freed) (ha : kd i' t = .alloc) {g : Nat → BitVec 64} {cap : Nat → Nat} :
    (cBlocks i' g cap).Perm (slot g 0 .alloc t ++ cBlocks i g cap) := by
  have hfr : ∀ n u, slot g n .freed u = [] := fun _ _ => rfl
  have hal : ∀ n, slot g n .alloc t = slot g 0 .alloc t := fun _ => rfl
  rw [List.perm_iff_count]
  intro x
  interval_cases t
  · simp only [cBlocks, treeC, ha, hf, hk 1 (by decide) (by decide), hk 2 (by decide) (by decide), hal, hfr,
      List.count_append, List.count_nil]
    omega
  · simp only [cBlocks, treeC, ha, hf, hk 0 (by decide) (by decide), hk 2 (by decide) (by decide), hal, hfr,
      List.count_append, List.count_nil]
    omega
  · simp only [cBlocks, treeC, ha, hf, hk 0 (by decide) (by decide), hk 1 (by decide) (by decide), hal, hfr,
      List.count_append, List.count_nil]
    omega

/-- **The `free` of tree `t`'s groups' old block** (`cf<t>` to `fr<t>`, `rl_free`, `t` the trees done
at `A`): its capacity not `0` there, the block part c holds is live, a `Blk` and no scratch's line;
after it the tree's groups freed (`kd`), the others alike. -/
theorem cf_fr (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {A C : Cut2}
    (hAp : Plain A) (hCp : Plain C) (hcf : cfCut A.i = true)
    (hk : ∀ u < 3, u ≠ doneIdx A.i → kd C.i u = kd A.i u) (ho : kd A.i (doneIdx A.i) = .old)
    (hf : kd C.i (doneIdx A.i) = .freed) (hdi : doneIdx C.i = doneIdx A.i) (hna : ∀ u < 3, kd C.i u ≠ .alloc)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hok : walkR A [] [C] cdCallee [] cdPanics (some lv) = true) (hck : cOk A [] [C] cdCallee (some lv) = true)
    (hcr : callR A C cdCallee [(.rdi, .var (1700 + 10 * doneIdx A.i + 8))] (some lv) = true)
    (hfr : lbOk C "free" (some lv) = true) (hres : cdCallee C = {}) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9)
    (hcfC : cfCut C.i = false) :
    Eventually (step1 Host.exe) (fun s => CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 C
      (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) C.i) s ∨ AtStop s) st := by
  have hlt := cfCut_lt hcf
  have hA0 : A.i ≠ 6253 := fun h => absurd hcf (by rw [h]; decide)
  refine rl_walkR hp hpre hS hAp (fun _ h => absurd h List.not_mem_nil) hA hw hok cdPanics_sites
    (X' := fun _ => fun _ _ _ => True) (fun _ _ _ h => absurd h List.not_mem_nil) (fun _ _ h => .inr h)
    (fun _ h => absurd h List.not_mem_nil) ?_ (fun _ _ _ hn => absurd hn List.not_mem_nil)
  rintro lf hlf lb C' hC' hs he st1 ⟨hm, -, hpc⟩
  simp only [List.mem_singleton] at hC'
  subst C'
  rw [hs] at hpc
  have hlb : lb = "free" := lbOk_leaf hfr hlf hs
  obtain ⟨hkeys, hres', hp26, hkp, hexf, hlim, hrsp, hregs⟩ := callR_leaf hcr hlf hs
  have hgl := (cOk_call hck hlf (List.mem_singleton_self _) hs).1
  rw [hres] at hkeys hres' hp26 hkp hexf hlim he hgl
  have hex : ∀ j, rlKeep j = true → (exOf ({} : Callee).res ({} : Callee).resM).contains j = false :=
    fun j _ => rfl
  have hrdi : reg st1.data .rdi = stG g (doneIdx A.i) 8 :=
    hm.regs .rdi _ (hregs (.rdi, .var (1700 + 10 * doneIdx A.i + 8)) (by simp))
  refine Eventually.mono (rl_free hpre hS hSr hfree hAp hAb hCp hA hm hrsp hlb hpc he hp26 hkeys hres'
    (fun j hj => rlKeep_lookup hkp (rlKeep_PRG hj)) (fun j hj => hex j (rlKeep_PRG hj))
    (by simpa using hlim) (n := 1536 * (stG g (doneIdx A.i) 7).toNat)
    (X' := xcAt T sc (Blk σ0 m0 T pool wp cell sc a) C.i) (fun σ _ hx _ => ?_) fun σ σ' st2 _ hx hl hcl => ?_)
    fun s h => .inl ⟨_, h⟩
  · obtain ⟨⟨cap, -, ho'⟩, hnz, -⟩ := hx
    have hb := (cBlocks_free hlt hk ho hf (cap := cap) (hnz hcf)).mem_iff.mpr (List.mem_cons_self ..)
    rw [hrdi]
    exact ⟨(ho'.live _ hb).1, (ho'.live _ hb).2, ho'.noLine.keep (fun _ _ _ _ => rfl) fun x hx => by
      rw [List.mem_singleton.mp hx]; exact hb⟩
  obtain ⟨⟨cap, hcap, ho'⟩, hnz, hrf, hdr⟩ := hx
  have hp := ho'.perm (cBlocks_free hlt hk ho hf (cap := cap) (hnz hcf))
  have hO : Owns (Blk σ0 m0 T pool wp cell sc a) T sc (cBlocks C.i g cap) σ' st2.data.dmem := by
    rcases hl with hl | hl
    · exact (hp.sub (List.sublist_cons_self _ _)).keep hcl fun b hb => by rw [hl]; exact hb
    · rw [hrdi] at hl
      have := hp.free (List.mem_cons_self ..) hcl hl
      rwa [List.erase_cons_head] at this
  have hg : ∀ j, rlKeep j = true →
      gC (σOf (exOf ({} : Callee).res ({} : Callee).resM) A C lf.S) ({} : Callee).res ({} : Callee).resM
        (A.envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (rlKeep_lookup hkp hj) (hex j hj)
  have hg' : ∀ j, glKeep j = true →
      gC (σOf (exOf ({} : Callee).res ({} : Callee).resM) A C lf.S) ({} : Callee).res ({} : Callee).resM
        (A.envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (hgl j (cdKeep_gl hj)).1 (hgl j (cdKeep_gl hj)).2
  refine ⟨⟨cap, fun u hu => ?_, by rw [cBlocks_carry hg hg' hna]; exact hO⟩,
    fun hc' => (by rw [hcfC] at hc'; cases hc'), RunsFit.carryR hrf hg,
    fun _ => (hdr hA0).carry hg fun j hj => gC_keep (hgl j (cdKeep_d hj)).1 (hgl j (cdKeep_d hj)).2⟩
  rw [hdi] at hu
  rw [hg' _ (by simp only [glKeep, Bool.or_eq_true, beq_iff_eq]; omega)]
  exact hcap u hu

/-- At one of the cuts `Bs` of part c with its facts, or at a stop. -/
abbrev XNextC (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (Bs : List Cut2) (s : MachineState) : Prop :=
  (∃ B ∈ Bs, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 B (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i) s) ∨
    AtStop s

/-- **From after tree `t`'s `free` (`fr<t>`)**: the next trees' cuts (`xc_edge`) or its new groups'
block, `posix_memalign(672(%rsp), 64, n)` returning to `pm<t>` (`rl_posixMemalign`, RDX its count's
bytes, `pmOk`): on success the block, its address at 672 (ghost 1231), joins part c's (`Owns.alloc`,
tree `t` `alloc` there). -/
theorem fr_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) {A C : Cut2}
    {Bs : List Cut2} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B) (hCp : Plain C) (hlt : doneIdx A.i < 3)
    (hk : ∀ u < 3, u ≠ doneIdx A.i → kd C.i u = kd A.i u) (hf : kd A.i (doneIdx A.i) = .freed)
    (ha : kd C.i (doneIdx A.i) = .alloc) (hdi : doneIdx C.i = doneIdx A.i) (hna : ∀ u < 3, kd A.i u ≠ .alloc)
    (hpmC : pmCut C.i = true) (hcfC : cfCut C.i = false) (hA0 : A.i ≠ 6253) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hok : walkR A Bs [C] cdCallee [] cdPanics (some lv) = true) (hck : cOk A Bs [C] cdCallee (some lv) = true)
    (hcr : callR A C cdCallee [(.rdi, .ptr 8 672), (.rsi, .lit 64)] (some lv) = true)
    (hlb : lbOk C "posix_memalign" (some lv) = true)
    (hcal : cdCallee C = { res := [(.rax, 1230)], resM := [(8, 672, 1231)], clim := [(8, 672, 680)] })
    (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 (C :: Bs)) st := by
  refine rl_walkR hp hpre hS hAp hBs hA hw hok cdPanics_sites
    (X' := fun B => xcAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
    (fun _ hlf _ hB hst hc _ _ _ hg _ hcl hx => xc_edge hck hlf hB hst hc hg hcl hx) (fun _ _ h => .inr h)
    (fun B hB _ g' h => .done _ (.inl ⟨B, List.mem_cons_of_mem _ hB, g', h⟩)) ?_
    (fun _ _ _ hn => absurd hn List.not_mem_nil)
  rintro lf hlf lb C' hC' hs he st1 ⟨hm, hcd, hpc⟩
  simp only [List.mem_singleton] at hC'
  subst C'
  rw [hs] at hpc
  have hlb' : lb = "posix_memalign" := lbOk_leaf hlb hlf hs
  obtain ⟨hkeys, hres, hp26, hkp, hexf, hlim, hrsp, hregs⟩ := callR_leaf hcr hlf hs
  obtain ⟨hgl, hpmk⟩ := cOk_call hck hlf (List.mem_singleton_self _) hs
  have hpm' := hpmk hpmC
  simp only [pmOk, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpm'
  obtain ⟨⟨hrdx, hbnd⟩, hnz⟩ := hpm'
  have hbnd' := bndS_eval (mem_of_allOf hcd hbnd)
  have hnz' := zS_eval (mem_of_allOf hcd hnz)
  have hrdxN : (reg st1.data .rdx).toNat = 1536 * (g (1205 + 10 * doneIdx A.i)).toNat := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx, szS_eval _ _ hbnd']; rfl
  have hrdx0 : 0 < (reg st1.data .rdx).toNat := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have : (szS (.var (1205 + 10 * doneIdx A.i))).eval (A.envAt k g st.data) = 0 := BitVec.eq_of_toNat_eq h0
    simp [this] at hnz'
  rw [hcal] at hlim hgl
  have he' : callOk2 (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res (cdCallee C).resM
      A C (pOf (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (exOf (cdCallee C).res (cdCallee C).resM) A C)
      lf.S (limOf lf.S) [(8, 672, 680)] [] = true := by
    rw [← show (cdCallee C).clim = [(8, 672, 680)] by rw [hcal]]; exact he
  have hex : ∀ j, rlKeep j = true → (exOf (cdCallee C).res (cdCallee C).resM).contains j = false :=
    fun j hj => Bool.eq_false_iff.mpr fun h => by
      have := List.any_eq_true.mpr ⟨j, List.contains_iff_mem.mp h, hj⟩
      rw [hexf] at this; cases this
  have hrsi : ∃ j, 3 ≤ j ∧ (reg st1.data .rsi).toNat = 2 ^ j :=
    ⟨6, by decide, by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (hregs (.rsi, .lit 64) (by simp))]; rfl⟩
  have hrdi : reg st1.data .rdi = (A.envAt k g st.data).base 8 + BitVec.ofNat 64 672 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (hregs (.rdi, .ptr 8 672) (by simp))]
    show (A.envAt k g st.data).base 8 + BitVec.ofInt 64 ((672 : Nat) : Int) = _
    rfl
  refine Eventually.mono (rl_posixMemalign hpre hS hSr hpm hAp hAb hCp hA hm hrsp hlb' hpc (o := 672) (by decide)
    he' hp26 hkeys hres (fun j hj => rlKeep_lookup hkp (rlKeep_PRG hj)) (fun j hj => hex j (rlKeep_PRG hj))
    hlim (hregs (.rdi, .ptr 8 672) (by simp)) hrsi
    (X' := xcAt T sc (Blk σ0 m0 T pool wp cell sc a) C.i) fun σ σ' st2 _ hx hc hout => ?_)
    fun s h => .inl ⟨C, List.mem_cons_self .., _, h⟩
  obtain ⟨⟨cap, hcap, ho⟩, -, hrf, hdr⟩ := hx
  have hg : ∀ j, rlKeep j = true → gC (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res
      (cdCallee C).resM (A.envAt k g st.data) st2.data j = g j := fun j hj => gC_keep (rlKeep_lookup hkp hj) (hex j hj)
  have hg' : ∀ j, glKeep j = true → gC (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res
      (cdCallee C).resM (A.envAt k g st.data) st2.data j = g j := fun j hj => by
    rw [hcal]; exact gC_keep (hgl j (cdKeep_gl hj)).1 (hgl j (cdKeep_gl hj)).2
  have hperm := (cBlocks_alloc hlt hk hf ha (cap := cap)
    (g := gC (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res
      (cdCallee C).resM (A.envAt k g st.data) st2.data))
  rw [cBlocks_carry hg hg' hna] at hperm
  have hc5 := hg' (1205 + 10 * doneIdx A.i) (by simp only [glKeep, Bool.or_eq_true, beq_iff_eq]; omega)
  refine ⟨⟨cap, fun u hu => ?_, ?_⟩, fun h => (by rw [hcfC] at h; cases h), RunsFit.carryR hrf hg,
    fun _ => (hdr hA0).carry hg fun j hj => by
      rw [hcal]; exact gC_keep (hgl j (cdKeep_d hj)).1 (hgl j (cdKeep_d hj)).2⟩
  · rw [hdi] at hu
    rw [hg' _ (by simp only [glKeep, Bool.or_eq_true, beq_iff_eq]; omega)]
    exact hcap u hu
  have e30 : gC (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res (cdCallee C).resM
      (A.envAt k g st.data) st2.data 1230 = reg st2.data .rax := by
    rw [hcal]; rfl
  have e31 : gC (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res (cdCallee C).resM
      (A.envAt k g st.data) st2.data 1231 = word st2.data.dmem (reg st1.data .rdi) := by
    rw [hrdi, hcal]; rfl
  rcases hout with ⟨q, hrax, hwo, hlv, hld, hblk⟩ | ⟨hrax, hlv⟩
  · have hq : slot (gC (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res
        (cdCallee C).resM (A.envAt k g st.data) st2.data) 0 .alloc (doneIdx A.i) =
        [(q, (reg st1.data .rdx).toNat)] := by
      have hw : word st2.data.dmem (reg st1.data .rdi) = q := by
        rw [word_of_usizeAt (usizeAt_of_wordAt hwo q.isLt)]; simp
      simp only [slot, e30, e31, hc5, hrax, hw, hrdxN, ↓reduceIte]
    rw [hq] at hperm
    exact (ho.alloc hrdx0 (hblk hrdx0) hc hlv hld fun b hb _ => hb).perm hperm.symm
  · have hq : slot (gC (σOf (exOf (cdCallee C).res (cdCallee C).resM) A C lf.S) (cdCallee C).res
        (cdCallee C).resM (A.envAt k g st.data) st2.data) 0 .alloc (doneIdx A.i) = [] := by
      simp only [slot, e30, hrax, ↓reduceIte]
    rw [hq, List.nil_append] at hperm
    exact (ho.keep hc fun b hb => by rw [hlv]; exact hb).perm hperm.symm

/-- The step's facts at a cut of part c. -/
abbrev XAt (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (A : Cut2) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
    (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
      (xcAt T sc (Blk σ0 m0 T pool wp cell sc a) A.i) g d) g st

/-- **`c0 → h721`**. -/
theorem c0_h721 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 c0 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [h721]) st :=
  xc_to hp hpre hS c0_plain (by simp [h721_plain]) hA wc0 (wc0 ▸ okc0) (wc0 ▸ ckc0)

omit [Host] in
theorem eqA_plain : Plain eqA := cutL_plain

/-- **Part a's last cut into part c** (`eqA → c0`): from `eqA` with `PR` and part a's facts `X`,
which hold the trees' and the `SplitEq`'s blocks (`Owns` of `liveBlocks`) with each tree's runs within
their capacity (`RunsFit`), the walk (`okEqA`) reaches `c0` with part c's facts (`xcAt_c0`), or tree
0's `leave_groups` call returning to `lgA 6359` (its check `callE lgCallee`), left to `hlg`. -/
theorem eqA_c0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    (hX : ∀ σr g d, X σr g d →
      Owns (Blk σ0 m0 T pool wp cell sc a) T sc (liveBlocks g) σr d.dmem ∧ RunsFit g)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) eqA
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {R : MachineState → Prop}
    (hlg : ∀ lv, run code jumpTargets stopsA2 eqA.i eqA.S = some lv → ∀ lf ∈ lv, ∀ l,
      lf.stop = .call l (lgA 6359).i → callE lgCallee eqA (lgA 6359) lf.S = true →
      ∀ st1, lf.Holds (eqA.envAt k g st.data) k st1 → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe)
      (fun s => (∃ g', XAt k rt S σ0 T pool wp cell dtpoff sc a m0 c0 g' s) ∨ R s) st :=
  rl_walkR hp hpre hS eqA_plain (by simp [c0_plain]) hA wEqA (wEqA ▸ okEqA)
    (fun _ h => absurd h List.not_mem_nil)
    (X' := fun _ => xcAt T sc (Blk σ0 m0 T pool wp cell sc a) c0.i)
    (fun _ _ _ _ _ _ σr _ _ hg _ hcl hx => by
      obtain ⟨ho, hrf⟩ := hX σr g st.data hx
      exact xcAt_c0 (by rw [liveBlocks_carry hg]; exact ho.keep hcl fun _ h => h) (RunsFit.carryR hrf hg))
    (fun h => absurd rfl h)
    (fun B hB s g' h => .done _ (.inl ⟨g', by obtain rfl := List.mem_singleton.mp hB; exact h⟩))
    (fun lf hlf l C hC hs he st1 hh => by
      obtain rfl := List.mem_singleton.mp hC
      exact (hlg _ wEqA lf hlf l hs he st1 hh).mono fun _ h => .inr h)
    (fun _ _ _ hn => absurd hn List.not_mem_nil)

/-- **From `h721`: the old blocks' `free`s or the next tree, or part d**. -/
theorem h721_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 h721 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [cf0, fr0, cf1, fr1, cf2, fr2, d0]) st :=
  xc_to hp hpre hS h721_plain
    (by simp [cf0_plain, fr0_plain, cf1_plain, fr1_plain, cf2_plain, fr2_plain, d0_plain]) hA wh721
    (wh721 ▸ okh721) (wh721 ▸ ckh721)

/-- **From `pm0`: tree 1's old block's `free` or its allocation, tree 2's, or part d**. -/
theorem pm0_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 pm0 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [cf1, fr1, cf2, fr2, d0]) st :=
  xc_to hp hpre hS pm0_plain (by simp [cf1_plain, fr1_plain, cf2_plain, fr2_plain, d0_plain]) hA wpm0
    (wpm0 ▸ okpm0) (wpm0 ▸ ckpm0)

/-- **From `pm1`: tree 2's old block's `free` or its allocation, or part d**. -/
theorem pm1_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 pm1 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [cf2, fr2, d0]) st :=
  xc_to hp hpre hS pm1_plain (by simp [cf2_plain, fr2_plain, d0_plain]) hA wpm1 (wpm1 ▸ okpm1) (wpm1 ▸ ckpm1)

/-- **From `pm2`: part d**. -/
theorem pm2_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 pm2 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [d0]) st :=
  xc_to hp hpre hS pm2_plain (by simp [d0_plain]) hA wpm2 (wpm2 ▸ okpm2) (wpm2 ▸ ckpm2)

/-- **The `free` of tree 0's groups' old block** (`cf0 → fr0`). -/
theorem cf0_fr0 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 cf0 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [fr0]) st :=
  Eventually.mono (cf_fr hp hpre hS hSr hfree cf0_plain fr0_plain rfl (by decide) (by decide) (by decide) rfl
    (by decide) hA wcf0 (wcf0 ▸ okcf0) (wcf0 ▸ ckcf0) (wcf0 ▸ crcf0) (wcf0 ▸ frcf0) rfl (by decide) rfl) fun _ h => h.imp_left fun h => ⟨_, List.mem_singleton_self _, h⟩

/-- **The `free` of tree 1's groups' old block** (`cf1 → fr1`). -/
theorem cf1_fr1 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 cf1 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [fr1]) st :=
  Eventually.mono (cf_fr hp hpre hS hSr hfree cf1_plain fr1_plain rfl (by decide) (by decide) (by decide) rfl
    (by decide) hA wcf1 (wcf1 ▸ okcf1) (wcf1 ▸ ckcf1) (wcf1 ▸ crcf1) (wcf1 ▸ frcf1) rfl (by decide) rfl) fun _ h => h.imp_left fun h => ⟨_, List.mem_singleton_self _, h⟩

/-- **The `free` of tree 2's groups' old block** (`cf2 → fr2`). -/
theorem cf2_fr2 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 cf2 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 [fr2]) st :=
  Eventually.mono (cf_fr hp hpre hS hSr hfree cf2_plain fr2_plain rfl (by decide) (by decide) (by decide) rfl
    (by decide) hA wcf2 (wcf2 ▸ okcf2) (wcf2 ▸ ckcf2) (wcf2 ▸ crcf2) (wcf2 ▸ frcf2) rfl (by decide) rfl) fun _ h => h.imp_left fun h => ⟨_, List.mem_singleton_self _, h⟩

/-- **From `fr0`**: tree 0's new groups' block (`pm0`), the next trees', or part d. -/
theorem fr0_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 fr0 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 (pm0 :: [cf1, fr1, cf2, fr2, d0])) st :=
  fr_next hp hpre hS hSr hpm fr0_plain (by simp [cf1_plain, fr1_plain, cf2_plain, fr2_plain, d0_plain])
    pm0_plain (by decide) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide) hA wfr0
    (wfr0 ▸ okfr0) (wfr0 ▸ ckfr0) (wfr0 ▸ crfr0) (wfr0 ▸ lbfr0) rfl (by decide)

/-- **From `fr1`**: tree 1's new groups' block (`pm1`), the next trees', or part d. -/
theorem fr1_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 fr1 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 (pm1 :: [cf2, fr2, d0])) st :=
  fr_next hp hpre hS hSr hpm fr1_plain (by simp [cf2_plain, fr2_plain, d0_plain])
    pm1_plain (by decide) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide) hA wfr1
    (wfr1 ▸ okfr1) (wfr1 ▸ ckfr1) (wfr1 ▸ crfr1) (wfr1 ▸ lbfr1) rfl (by decide)

/-- **From `fr2`**: tree 2's new groups' block (`pm2`), the next trees', or part d. -/
theorem fr2_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : XAt k rt S σ0 T pool wp cell dtpoff sc a m0 fr2 g st) :
    Eventually (step1 Host.exe) (XNextC k rt S σ0 T pool wp cell dtpoff sc a m0 (pm2 :: [d0])) st :=
  fr_next hp hpre hS hSr hpm fr2_plain (by simp [d0_plain])
    pm2_plain (by decide) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide) hA wfr2
    (wfr2 ▸ okfr2) (wfr2 ▸ ckfr2) (wfr2 ▸ crfr2) (wfr2 ▸ lbfr2) rfl (by decide)

end

end

end ProverAsm.Bus.X64.Products.RL.CD
