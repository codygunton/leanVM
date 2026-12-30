module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Steps2
public import ProverAsm.Commit.X64.Twiddle
public import ProverAsm.Bus.X64.LayoutTables.Pair.Frame

/-!
# `step_sums`' sums trampoline: a group's folds

`s98`: a group's entry, to its first block. `s115`: `fold_group` on a block, by the instance of the group's count of slots; `out` then holds the
rows of the group's fold on the block's `64` steps (`OutF`).
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift FoldGroupSpecR FoldGroupPre FoldGroupPost Conf OutAt)
open ProverAsm.Statement.Commit (UsizeAt KsAt)
open ProverAsm.Bus.X64.LayoutTables.Pair (wordAt_of_usizeAt)

/-! ## The facts -/

@[expose] public section

/-- Group `G`: its table and its slots. -/
def Layout.grp (y : Layout) (G : Nat) : Nat × List Nat := y.gs.getD G (0, [])

/-- Row `q` of group `G`'s fold on the block of steps from `s`. -/
def Layout.foldV (y : Layout) (G s q : Nat) : LeanVM.Parameters.E :=
  (ProverAsm.Model.KeccakGkr.foldGroup (ProverAsm.Model.KeccakGkr.groupChunks (y.grp G).2.length)
    (ProverAsm.Model.KeccakGkr.BitFold.new (y.row (y.grp G))) y.committed y.n (y.grp G).2 s).getD q 0

/-- `out` holds group `G`'s fold on the block from step `s`. -/
def OutF (L : Lay) (x : Ctx) (G s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  OutAt d.dmem (g 17 + BitVec.ofNat 64 (128 + L.d)) (x.y.foldV G s)

variable [Kraken.Labels]

/-- In task `t`'s group `G`, block `b`. -/
structure InB (x : Ctx) (t G b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends InG x t G g d where
  hb : b < 8
  g44 : g 44 = BitVec.ofNat 64 (x.y.grp G).1
  g46 : g 46 = x.y.sps.getD G 0
  g47 : g 47 = BitVec.ofNat 64 (x.y.grp G).2.length
  g48 : g 48 = BitVec.ofNat 64 (G + 1)
  g49 : g 49 = x.y.fp + BitVec.ofNat 64 (56 * G)

/-- A block's start. -/
def P115 (x : Ctx) (t G b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InB x t G b g d ∧ g 56 = BitVec.ofNat 64 b ∧ g 57 = x.y.elA (x.y.lo t + 64 * x.y.K * b) ∧ x.Buffer t G b d

/-- A call of `fold_group::<N>`. -/
def PC (x : Ctx) (N t G b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P115 x t G b g d ∧ g 59 = BitVec.ofNat 64 (512 * t + 64 * b) ∧ 8 * (x.y.grp G).2.length = N

/-- A call's return. -/
def PR (L : Lay) (x : Ctx) (t G b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P115 x t G b g d ∧ OutF L x G (512 * t + 64 * b) g d

end

public section

/-! ## The groups -/

open ProverAsm.Model.KeccakGkr in
/-- A group has `1`, `2`, `4` or `8` slots. -/
theorem splitGroups_len : ∀ (fuel : Nat) (l : List Nat), ∀ g ∈ splitGroups fuel l, g.length = 1 ∨ g.length = 2 ∨ g.length = 4 ∨ g.length = 8
  | 0, _, g, hg => by simp [splitGroups] at hg
  | _ + 1, [], g, hg => by simp [splitGroups] at hg
  | fuel + 1, a :: l, g, hg => by
    rw [splitGroups] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · have hle : 2 ^ Nat.log2 (a :: l).length ≤ (a :: l).length := Nat.log2_self_le (by simp)
      rw [List.length_take, Nat.min_eq_left (by omega)]
      rcases (by omega : Nat.log2 (a :: l).length = 0 ∨ Nat.log2 (a :: l).length = 1 ∨ Nat.log2 (a :: l).length = 2 ∨
        3 ≤ Nat.log2 (a :: l).length) with e | e | e | e
      · rw [e]; decide
      · rw [e]; decide
      · rw [e]; decide
      · have : 2 ^ 3 ≤ 2 ^ Nat.log2 (a :: l).length := Nat.pow_le_pow_right (by decide) e
        omega
    · exact splitGroups_len fuel _ g hg

open ProverAsm.Model.KeccakGkr in
theorem stepGroups_len {wts : List (Array LeanVM.Parameters.E)} {a : Nat × List Nat} (h : a ∈ stepGroups wts) :
    a.2.length = 1 ∨ a.2.length = 2 ∨ a.2.length = 4 ∨ a.2.length = 8 := by
  unfold stepGroups at h
  obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
  exact splitGroups_len _ _ g hg

/-- `committed`, word by word. -/
theorem ksAt_of_slice {d : DataMem} {a : BitVec 64} {xs : List LeanVM.Parameters.K}
    (h : ProverAsm.Statement.SliceAt 8 8 (ProverAsm.Statement.KAt fun _ ↦ True) d a.toNat xs) : KsAt d a xs := by
  obtain ⟨-, -, hnw, hel⟩ := h
  refine ⟨hnw, fun i hi ↦ ?_⟩
  have hl := ProverAsm.Commit.X64.Twiddle.length_flatMap_toBytes xs
  rw [hl] at hi
  have hq : i / 8 < xs.length := by omega
  have hb := (hel (i / 8) hq).2.1 (i % 8) (by simp [ProverAsm.Statement.leBytes]; omega)
  have ea : BitVec.ofNat 64 (a.toNat + 8 * (i / 8)) + BitVec.ofNat 64 (i % 8) = a + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]
  rw [ea] at hb
  rw [hb]
  have h2 := ProverAsm.Commit.X64.Twiddle.getElem?_flatMap_toBytes xs (i / 8) (i % 8) hq (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod, List.getElem?_eq_getElem (by rw [hl]; exact hi)] at h2
  rw [h2, List.getElem?_eq_getElem (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
  refine congrArg some ?_
  have hd : xs.getD (i / 8) 0 = xs[i / 8] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
  exact List.getElem_of_eq (by rw [leBytes_wordBytes, hd]) _

variable [Kraken.Labels] {L : Lay} {x : Ctx}

theorem Ok.grp_mem (h : Ok L x) {G : Nat} (hG : G < x.y.gs.length) : x.y.grp G ∈ x.y.gs ∧ x.y.grp G = x.y.gs[G] ∧ (x.y.grp G).1 < x.y.K ∧
    ((x.y.grp G).2.length = 1 ∨ (x.y.grp G).2.length = 2 ∨ (x.y.grp G).2.length = 4 ∨ (x.y.grp G).2.length = 8) := by
  have e : x.y.grp G = x.y.gs[G] := by rw [Layout.grp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hG, Option.getD_some]
  have hm : x.y.grp G ∈ x.y.gs := e ▸ List.getElem_mem hG
  have hs : x.y.grp G ∈ ProverAsm.Model.KeccakGkr.stepGroups x.y.wts := h.env.gs ▸ hm
  exact ⟨hm, e, (ProverAsm.Model.KeccakGkr.mem_stepGroups hs).1, stepGroups_len hs⟩

/-- A group's entry's words, read at a cut. -/
theorem Ok.grpWords (h : Ok L x) {G : Nat} (hG : G < x.y.gs.length) {g : Nat → BitVec 64} {d : MachineData} (hB : Base x g d) :
    WordAt d.dmem (x.y.gp + BitVec.ofNat 64 (24 * G)) 8 (x.y.grp G).1 ∧
      WordAt d.dmem (x.y.gp + BitVec.ofNat 64 (24 * G) + BitVec.ofNat 64 8) 8 (x.y.sps.getD G 0).toNat ∧
      WordAt d.dmem (x.y.gp + BitVec.ofNat 64 (24 * G) + BitVec.ofNat 64 16) 8 (x.y.grp G).2.length ∧
      ∀ i < 24, RdG x.y (x.y.gp + BitVec.ofNat 64 (24 * G) + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, hg⟩ := h.env.groups
  obtain ⟨w0, w1, w2, -⟩ := hg G hG
  have hR : ∀ i < 24, RdG x.y (x.y.gp + BitVec.ofNat 64 (24 * G) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_ofNat (by omega) (by omega))))))))))
  have hw : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt x.m0.dmem (x.y.gp + BitVec.ofNat 64 (24 * G) + BitVec.ofNat 64 o) 8 v →
      WordAt d.dmem (x.y.gp + BitVec.ofNat 64 (24 * G) + BitVec.ofNat 64 o) 8 v := fun {o v} ho hv ↦ hv.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hB.read h (hR _ (by omega))
  refine ⟨?_, hw (by decide) ?_, hw (by decide) ?_, hR⟩
  · have := hw (o := 0) (by decide) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact wordAt_of_usizeAt w0)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact wordAt_of_usizeAt w1
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact wordAt_of_usizeAt w2

/-- A group's slots. -/
theorem Ok.slotB (h : Ok L x) {G : Nat} (hG : G < x.y.gs.length) : (x.y.sps.getD G 0).toNat + 8 * (x.y.grp G).2.length ≤ 2 ^ 64 ∧
    (∀ i < 8 * (x.y.grp G).2.length, RdG x.y (x.y.sps.getD G 0 + BitVec.ofNat 64 i)) ∧
    ∀ i (hi : i < (x.y.grp G).2.length), UsizeAt x.m0.dmem (x.y.sps.getD G 0 + BitVec.ofNat 64 (8 * i)) (x.y.grp G).2[i] := by
  obtain ⟨-, -, -, hnw, hs⟩ := h.env.groups.2 G hG
  exact ⟨hnw, fun i hi ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨G, hG, inRange_ofNat hi (by
    have := (x.y.sps.getD G 0).isLt; unfold Layout.grp at hi; omega)⟩))))))))), hs⟩

end

public section

variable [Host] {L : Lay} {x : Ctx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}
variable {code : List Directive} (C : TrampCode L code)

include C

/-- **A group's start**, to its first block. -/
theorem s98 (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) {t G : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH (c98 L) (P98 x t G) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c115 L) (P115 x t G 0) g' st') st := by
  obtain ⟨hI, g40, hbuf⟩ := hA.p
  have hB := hI.toBase
  obtain ⟨w0, w1, w2, hR⟩ := h.grpWords hI.hG hB
  obtain ⟨-, -, htab, -⟩ := h.grp_mem hI.hG
  let env := (c98 L).envAt k g st.data
  have hb11 : env.base 11 = x.y.gp + BitVec.ofNat 64 (24 * G) := g40
  have l0 : (Sym.load 11 0 8).eval env = BitVec.ofNat 64 (x.y.grp G).1 := by
    refine LibcWitness.load_of_wordAt ?_
    rw [hb11, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact w0
  have l8 : (Sym.load 11 8 8).eval env = x.y.sps.getD G 0 := by
    refine (LibcWitness.load_of_wordAt (by rw [hb11]; exact w1)).trans ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l16 : (Sym.load 11 16 8).eval env = BitVec.ofNat 64 (x.y.grp G).2.length :=
    LibcWitness.load_of_wordAt (by rw [hb11]; exact w2)
  have hin : (c98 L).In x.Rd x.Wr g := h.cutIn (ex := [(40, 24)]) hA.fixed hB rfl (fun r h0 h1 ↦ by
    show r ∈ roB ++ [11]
    interval_cases r <;> decide)
    fun r j n h11 hj i hi ↦ by
      have hr : r = 11 := by have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
      subst hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
      exact ⟨.inl (by rw [g40]; exact hR i hi), fun hn ↦ absurd (show 11 ∈ roB ++ [11] by decide) hn⟩
  refine At2.walkR hl hp hA hin C.w98 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨-, hc, -⟩
    refine absurd hc (C.bad env ?_)
    have hK := h.K
    have : (x.y.grp G).1 < 2 ^ 64 := by have := (lay_nums h.hL).1; omega
    rw [l0, toNat_ofNat_of this, ← hK]
    exact htab
  · rintro st1 ⟨hm, -, hpc⟩
    obtain ⟨hB', hb⟩ := leafF h (g' := gOf σGroup env) hA hB (ex := [(40, 24)]) rfl hm (frame_le L).1
      (edge_lim C.ok_w98.1) fun j h1 h2 ↦ by interval_cases j <;> rfl
    refine .done _ ⟨_, edge (B := c115 L) hA hm hpc C.ok_w98 (fun _ h ↦ .inl h) (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl
      ⟨{ hB' with t1 := hI.t1, t2 := hI.t2, g50 := hI.g50, g51 := hI.g51, g52 := hI.g52, hG := hI.hG, g45 := hI.g45, g53 := hI.g53, g54 := hI.g54,
                  g55 := hI.g55, hb := by decide, g44 := l0, g46 := l8, g47 := l16, g48 := ?_, g49 := ?_ }, rfl, ?_, buffer_congr hb hbuf⟩⟩
    · show BinOp.apply .add .W64 (g 45) (BitVec.ofNat 64 1) = _
      rw [hI.g45, BitVec.ofNat_add]; simp [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 (g 37) (BinOp.apply .mul .W64 (g 45) (BitVec.ofNat 64 56)) = _
      rw [hI.g45, hB.g37, mul_val, Nat.mul_comm]
      simp [BinOp.apply, low_W64, ext_W64]
    · exact hI.g52

end

end ProverX64V3Clmul.KeccakGkr.StepSums
