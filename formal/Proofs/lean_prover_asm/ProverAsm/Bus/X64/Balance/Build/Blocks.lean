module

public import ProverAsm.Bus.X64.Balance.Build.Sizes
import Elf.X64.Sym.Cfg.RtPost

/-!
# `prove_balance`'s blocks' loop (1065 to 1195): the store and the loop's edges

For each block `b` of side `s` the code builds its terms (1094 to 1123), then pushes its `LeafBlock` onto the
blocks' `Vec`: `grow_one` when full (1138, 1156), the 88 bytes stored at `buf + 88 len` (1159). It then goes on to
block `b + 1` (`c1065 s`), or after the side's last block to the next side's head (`c915 (s + 1)`), or after the
last side's to the levels' cut (`c1195`).

- `Q1159`: at the store, `SQ` with room in the `Vec` (its length below its capacity), the block's facts;
- `edge_blk`: an edge to a cut whose regions 7 and 8 are the block's offset in layout `s`'s offsets (a block of `L`)
  and the block (an entry region), as `c1065` and `c1138` have them;
- `e1159_1065`, `e1159_915`, `e1159_1195`: the store's leaves; `step_c1159`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult add_eq sub_eq mul_eq)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)
open ProverAsm.Transcript.X64Tier (LimbsAt)
open ProverAsm.Commit.X64 (unm_of_kept)

@[expose] public section

/-- **The block's facts** with its index in ghost `b`: below the side's count, its address (`32(%rsp)`, 1004),
the weights' count in ghost `w`, the weights (1013), `r9max` (1020), past the side's blocks (1029). -/
def BF (a : BalanceArgs) (s b w : Nat) (g : Nat → BitVec 64) : Prop :=
  (g b).toNat < len a s ∧ g 1004 = g (ptrG s) + BitVec.ofNat 64 (40 * (g b).toNat) ∧ g w = g (1240 + 8 * s) ∧
    g 1013 = g (1239 + 8 * s) ∧ g 1020 = BitVec.ofNat 64 r9max ∧ g 1029 = g (ptrG s) + BitVec.ofNat 64 (40 * len a s)

/-- **At the store** (1159): `SQ`, region 7 (1414) the slot `buf + 88 len`, the `Vec`'s length below its capacity,
the block's facts (RBP, ghost 32, the block; R12, 33, the weights' count). -/
def Q1159 (a : BalanceArgs) (s : Nat) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => SQ a L g ∧ g 1414 = g 1001 + g 1002 * BitVec.ofNat 64 88 ∧ (g 1002).toNat < (g 1081).toNat ∧
    BF a s 32 33 g

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-! ## A runtime call that regrows a block -/

/-- **The state's facts across a runtime call that regrows a block** `old` of `L` into `new`: the call, entered at
the frame's base with `Sr` bytes of stack, returns as `RtPost` with a gift `G` within `old` or bytes of the entry's
data memory that are none of the runtime's and no inputs; the runtime takes of `G` only `old`'s bytes, keeps the
other blocks of `L` live, and hands out `new` from its memory, unmapped memory or `old`. The blocks become `new`
and `L` without `old`. -/
theorem StateB.regrow (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {σ : RtState} {L : List (BitVec 64 × Nat)}
    (hs : StateB rt σ0 m0 a σ L d1) {σ' : RtState} {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2)
    {old : BitVec 64 × Nat} (hold : old ∈ L)
    (hG : ∀ q, G q → InRange old.1 old.2 q ∨ ((m0.dmem.get? q).isSome ∧ ¬σ0.own q ∧ ¬a.inputs q))
    (hGo : ∀ q, σ'.own q → G q → InRange old.1 old.2 q) (hlive : ∀ x ∈ L, x ≠ old → x ∈ σ'.live)
    {new : BitVec 64 × Nat} (hnew : Handed Sr σ σ' (InRange old.1 old.2) d1 d2 new.1 new.2)
    (hnl : new ∈ σ'.live) (hn : 0 < new.2) :
    StateB rt σ0 m0 a σ' (new :: L.filter (· ≠ old)) d2 := by
  obtain ⟨hrt, hk0, hB, hin⟩ := hs
  have hk := hpost.keep
  have hfr := hpost.2.2.2.1
  have hla := hpost.2.2.1
  have honw : NoWrap old.1 old.2 := (hB.2 old hold).2.1.2.1
  have hold_src : ∀ q, InRange old.1 old.2 q → σ0.own q ∨ Unm m0 q := fun q hq =>
    (blk_byte hB (inBlk_of_range hold honw hq)).1
  have hsrc : ∀ q, σ.own q ∨ (d1.dmem.get? q).isNone ∨ InRange old.1 old.2 q → σ0.own q ∨ Unm m0 q := by
    rintro q (hq | hq | hq)
    · exact hrt.2.2 q hq
    · exact hk0.isNoneRt hq
    · exact hold_src q hq
  have hrt2 : RtAt rt σ0 m0 σ' d2 := by
    refine ⟨hpost.2.1, ⟨hla, hrt.call hpost⟩, fun q hq => ?_⟩
    rcases hpost.2.2.2.2.1 q hq with h1 | h1 | h1
    · exact hsrc q (.inl h1)
    · exact hsrc q (.inr (.inl h1))
    · exact hold_src q (hGo q hq h1)
  have hLk : ∀ x ∈ L.filter (· ≠ old), x ∈ L ∧ x ≠ old := fun x hx => by
    rw [List.mem_filter] at hx
    exact ⟨hx.1, by simpa using hx.2⟩
  have hBk : Blocks σ0 m0 σ' d2 (L.filter (· ≠ old)) := by
    refine ⟨hB.1.sublist List.filter_sublist, fun x hx => ?_⟩
    obtain ⟨hxL, hxo⟩ := hLk x hx
    obtain ⟨hpos, ⟨hmap, hnw, hby⟩, -⟩ := hB.2 x hxL
    have hxl := hlive x hxL hxo
    exact ⟨hpos, ⟨fun i hi => hk.getRt (hby i hi).2 (hmap i hi), hnw,
      fun i hi => ⟨(hby i hi).1, hla.1 x hxl i hi⟩⟩, hxl⟩
  refine ⟨hrt2, hk0.trans_rt hk (fun _ h => h) hrt.2.2, ⟨List.Pairwise.cons (fun x hx => ?_) hBk.1, fun x hx => ?_⟩,
      fun q hq => ?_⟩
  · obtain ⟨hxL, hxo⟩ := hLk x hx
    refine pw_apart hla.2.1 hnl (hlive x hxL hxo) fun he => ?_
    obtain ⟨hpos, ⟨hmap, -, hby⟩, -⟩ := hB.2 x hxL
    have h0 := (hnew.2.2 0 (by omega)).1
    rw [he] at h0
    rcases h0 with h0 | h0 | h0
    · exact (blk_byte hB (inBlk_of hxL (hB.2 x hxL).2.1.2.1 hpos)).2.1 h0
    · have := hmap 0 hpos
      rw [Option.isNone_iff_eq_none.mp h0] at this
      cases this
    · have hap := pw_apart hB.1 hxL hold hxo
      have hnwx := (hB.2 x hxL).2.1.2.1
      unfold NoWrap at hnwx honw
      rw [NativeRustcX64.Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h0
      unfold Apart at hap
      omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hn, ⟨hnew.1, hnew.2.1, fun i hi => ⟨hsrc _ (hnew.2.2 i hi).1, (hnew.2.2 i hi).2.1⟩⟩, hnl⟩
    · exact hBk.2 x hx
  · obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
    refine (hfr q fun hc => ?_).trans (hin q hq)
    rcases hc with hc | hc | hc | hc
    · exact entry_not_own hrt hmq hnq hc
    · exact hsq (scratch_byte h hSr hd hc).2
    · rcases hG q hc with hc | ⟨-, -, hc⟩
      · exact not_src hmq hnq (hold_src q hc)
      · exact hc hq
    · have := hk0.getRt hnq hmq
      rw [Option.isNone_iff_eq_none.mp hc] at this
      cases this

/-- **The state's facts across a runtime call that keeps the blocks**: as `StateB.regrow`, the gift `G` within the
blocks of `L` or bytes of the entry's data memory that are none of the runtime's and no inputs, every block of `L`
live after it. -/
theorem StateB.rtcall (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {σ : RtState} {L : List (BitVec 64 × Nat)}
    (hs : StateB rt σ0 m0 a σ L d1) {σ' : RtState} {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2)
    (hG : ∀ q, G q → InBlk L q ∨ ((m0.dmem.get? q).isSome ∧ ¬σ0.own q ∧ ¬a.inputs q))
    (hGo : ∀ q, σ'.own q → G q → InBlk L q) (hlive : ∀ x ∈ L, x ∈ σ'.live) :
    StateB rt σ0 m0 a σ' L d2 := by
  obtain ⟨hrt, hk0, hB, hin⟩ := hs
  have hk := hpost.keep
  have hfr := hpost.2.2.2.1
  have hla := hpost.2.2.1
  refine ⟨⟨hpost.2.1, ⟨hla, hrt.call hpost⟩, fun q hq => ?_⟩, hk0.trans_rt hk (fun _ h => h) hrt.2.2,
    ⟨hB.1, fun x hx => ?_⟩, fun q hq => ?_⟩
  · rcases hpost.2.2.2.2.1 q hq with h1 | h1 | h1
    · exact hrt.2.2 q h1
    · exact hk0.isNoneRt h1
    · exact (blk_byte hB (hGo q hq h1)).1
  · obtain ⟨hpos, ⟨hmap, hnw, hby⟩, -⟩ := hB.2 x hx
    exact ⟨hpos, ⟨fun i hi => hk.getRt (hby i hi).2 (hmap i hi), hnw,
      fun i hi => ⟨(hby i hi).1, hla.1 x (hlive x hx) i hi⟩⟩,
      hlive x hx⟩
  · obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
    refine (hfr q fun hc => ?_).trans (hin q hq)
    rcases hc with hc | hc | hc | hc
    · exact entry_not_own hrt hmq hnq hc
    · exact hsq (scratch_byte h hSr hd hc).2
    · rcases hG q hc with hc | ⟨-, -, hc⟩
      · exact not_src hmq hnq (blk_byte hB hc).1
      · exact hc hq
    · have := hk0.getRt hnq hmq
      rw [Option.isNone_iff_eq_none.mp hc] at this
      cases this

/-! ## Ghosts -/

omit [Host] in
theorem keepS2V_mem : ∀ j ∈ keepA ++ [1001, 1081, 1082], (j, Sym.var j) ∈ keepS2V :=
  fun _ hj => List.mem_map_of_mem hj

omit [Host] in
theorem keepS2_mem {s : Nat} (hs : s < 3) :
    ptrG s ∈ keepA ++ [1001, 1081, 1082] ∧ 1239 + 8 * s ∈ keepA ++ [1001, 1081, 1082] ∧
      1240 + 8 * s ∈ keepA ++ [1001, 1081, 1082] ∧ 1163 + 4 * s ∈ keepA ++ [1001, 1081, 1082] ∧
      1001 ∈ keepA ++ [1001, 1081, 1082] ∧ 1081 ∈ keepA ++ [1001, 1081, 1082] ∧ 1082 ∈ keepA ++ [1001, 1081, 1082] := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> decide

omit [Host] in
theorem keepA_mem {s : Nat} (hs : s < 3) :
    ptrG s ∈ keepA ∧ 1239 + 8 * s ∈ keepA ∧ 1163 + 4 * s ∈ keepA ∧ 1240 + 8 * s ∈ keepA := by
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> decide

omit [Host] in
/-- **`SQ` with one more block in the `Vec`**: the length on by one, below the capacity before. -/
theorem SQ.inc {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} (h : SQ a L g)
    (hlt : (g 1002).toNat < (g 1081).toNat) (hk : ∀ j ∈ keepA ++ [1001, 1081, 1082], g' j = g j)
    (hlo : ∀ j < 31, g' j = g j) (h1 : (g' 1002).toNat = (g 1002).toNat + 1) : SQ a L g' := by
  obtain ⟨hPA, ⟨-, h2, h3⟩, h4⟩ := h
  have hkA : ∀ j ∈ keepA, g' j = g j := fun j hj => hk j (List.mem_append_left _ hj)
  have e : ∀ j ∈ [1001, 1081, 1082], g' j = g j := fun j hj => hk j (List.mem_append_right _ hj)
  refine ⟨hPA.keep (fun x hx => hx) hkA hlo, ?_, ?_⟩
  · unfold VecI
    rw [e 1081 (by simp), e 1082 (by simp), h1]
    exact ⟨hlt, h2, h3.imp_right fun ⟨L1, L2, hL, hP⟩ => ⟨L1, L2, hL, hP.keep (fun x hx => hx) hkA hlo⟩⟩
  · rw [e 1001 (by simp), e 1082 (by simp)]
    exact h4

omit [Host] in
/-- `len + 1` below the capacity's `2^63 / 88`. -/
theorem len1_toNat {g : Nat → BitVec 64} (hlt : (g 1002).toNat < (g 1081).toNat) (hc : 88 * (g 1081).toNat < 2 ^ 63) :
    (g 1002 + BitVec.ofNat 64 1).toNat = (g 1002).toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem toNat_add_lt' (x : BitVec 64) {n : Nat} (h : x.toNat + n < 2 ^ 64) :
    (x + BitVec.ofNat 64 n).toNat = x.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## An edge to a block's cut -/

/-- **An edge to a cut whose regions 7 and 8 are the block's offset in layout `s`'s offsets and the block** (its
regions `rsF` then those two, both read-only, 7 born, the block an entry region; bounds `alignL`): given, after the
leaf, a block `b` of side `s`, layout `s`'s offsets in `L`, the two regions' ghosts, `B`'s aliases and `Q'`. -/
theorem edge_blk (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A B : Cut2} {XA : List Nat}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own))
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF)
    (hrs : B.rs = rsF ++ [(1411, 8), (1412, 40)]) (hro : B.ro = roF ++ [7, 8]) (hborn : B.born = [7])
    (hbd : B.bounds = alignL) {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)} {p : Nat}
    (hp7 : 7 ≤ p) (hok : leafOk A (.edge B p σo wo) lf = true) (hmiss : missesR XA lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st') {s : Nat} (hs : s < 3)
    (hB : ∀ σ L, StateB rt σ0 m0 a σ L st'.data → RegOk σ0 S m0 A (entryB ++ XA) g L → Q σ L g st.data →
      ∃ b o, b < len a s ∧ (o, 8 * len a s) ∈ L ∧
        gOf (sigmaOf A B lf.S) (A.envAt k g st.data) 1411 = o + BitVec.ofNat 64 (8 * b) ∧
        gOf (sigmaOf A B lf.S) (A.envAt k g st.data) 1412 = sideP m0 s + BitVec.ofNat 64 (40 * b) ∧
        (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) =
          (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
        Q' σ L (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a [8] B Q')
      (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  set g' := gOf (sigmaOf A B lf.S) (A.envAt k g st.data) with hg'
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hreg7 : (B.regions g')[7]? = some (g' 1411, 8) := by rw [Cut.regions_get, hrs, rsF_eq]; rfl
  have hreg8 : (B.regions g')[8]? = some (g' 1412, 40) := by rw [Cut.regions_get, hrs, rsF_eq]; rfl
  have hlen : ∀ {r b m}, (B.regions g')[r]? = some (b, m) → r < 9 := fun {r b m} hb => by
    rw [Cut.regions_get] at hb
    exact Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by rw [hrs, rsF_eq]; simp; omega)] at hb
      cases hb
  have h0B : (B.envAt k g' st'.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (B.regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlow 17 (by decide), base17 hA]
  have hlo5 : ∀ r ∈ [2, 3, 4, 5, 6], r ∈ B.ro := by rw [hro]; decide
  have hro78 : 7 ∈ B.ro ∧ 8 ∈ B.ro := by rw [hro]; decide
  refine edge_stepE (XB := [8]) h hS hA hrsA hlabA hrs (by rw [hrs, rsF_eq]; rfl)
    (by rw [hrs, rsF_eq, hborn]; rfl) (by rw [hbd]; rfl) hok hmiss hl (fun σ L hs' _ hq => ?_) hp7
  obtain ⟨b, o, hb, ho, e1411, e1412, hal, hq'⟩ := hB σ L hs' ‹_› hq
  obtain ⟨hnw, hin⟩ := side_range h hs (o := 40 * b) (n := 40) (by decide) (by omega)
  rw [← e1412] at hnw hin
  have hon : NoWrap o (8 * len a s) := (hs'.2.2.1.2 _ ho).2.1.2.1
  unfold NoWrap at hon
  have e7 : (g' 1411).toNat = o.toNat + 8 * b := by rw [e1411]; exact toNat_add_lt' _ (by omega)
  refine ⟨fun r b' n h7 hb' => ?_, fun r hr => ?_, fun r r2 b' n b2 n2 h7 hne hx hb' hb2 hro2 => ?_,
    hal, fun q hq => alignL_ok h hS h0B q (List.mem_append_right _ hq), hq'⟩
  · obtain rfl | rfl : r = 7 ∨ r = 8 := by have := hlen hb'; omega
    · rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inr ⟨by decide, (o, 8 * len a s), ho, show o.toNat ≤ _ by rw [e7]; omega,
        show _ ≤ o.toNat + 8 * len a s by rw [e7]; omega⟩
    · rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inl ⟨List.mem_singleton_self _, fun i hi => by
        obtain ⟨h1, h2, h3⟩ := input_byte h (hin i hi)
        exact ⟨h1, h2, h3⟩⟩
  · rw [List.mem_singleton] at hr
    subst hr
    refine ⟨by decide, by rw [hborn]; decide, fun b' n hb' => ?_⟩
    rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨fun i hi => hs'.2.1.getRt (input_byte h (hin i hi)).2.1 (input_byte h (hin i hi)).1, hnw,
      fun i hi => input_not_out h (hin i hi)⟩
  · have hr2 := hlen hb2
    rcases hx with hx | ⟨h72, hx2⟩
    · rw [List.mem_singleton] at hx
      subst hx
      rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have hro2' : r2 ∉ B.ro := hro2.resolve_left fun hc => hc hro78.2
      have h27 : r2 < 7 := by
        rcases (by omega : r2 < 7 ∨ r2 = 7) with h | rfl
        · exact h
        · exact absurd hro78.1 hro2'
      exact in_low h hS hA hrsA hlabA hrs hlow hlo5 (by decide) hnw hin h27 hb2 hro2'
    · rw [List.mem_singleton] at hx2
      have hr := hlen hb'
      obtain rfl : r2 = 7 := by omega
      obtain rfl : r = 8 := by omega
      exact absurd hro78 (by rintro ⟨h7', h8'⟩; rcases hro2 with h | h <;> contradiction)

/-- **`c1065`'s aliases**: R11 and `8 b` past layout `s`'s offsets, region 7's base. -/
theorem al1065 {s : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h1411 : g 1411 = g (1163 + 4 * s) + g 31 * BitVec.ofNat 64 8) :
    ∀ q ∈ (c1065 s).aliases, q.1.eval ((c1065 s).envAt k g d) =
      ((c1065 s).envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb7 : ((c1065 s).envAt k g d).base 7 = g 1411 :=
    Env.base_eq (show ((c1065 s).regions g)[7]? = some (g 1411, 8) by rw [Cut.regions_get]; rfl)
  intro q hq
  simp only [c1065, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [eval_mkAdd64, eval_mkBin, hb7, BitVec.ofInt_ofNat, BitVec.add_zero, mul_eq, h1411]; rfl
  · rw [eval_mkAdd64, eval_mkBin, hb7, BitVec.ofInt_ofNat, BitVec.add_zero, mul_eq, h1411, BitVec.add_comm]; rfl

omit [Host] in
theorem mul8_ofNat (x : BitVec 64) : x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  generalize x.toNat = n
  omega

/-! ## The store (1159) -/

/-- **The store to the next block's head**. -/
theorem e1159_1065 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
      (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1159 s) (.edge (c1065 s) 7 σo wo) lf = true) (hc1 : condIn end40 true lf = true)
    (hg : hasG (c1159 s) (c1065 s) [] (w1159vs0 s) lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1159 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s) (BaseE rt S σ0 m0 a [8] (c1065 s) (Q1065 a s))
      (gOf (sigmaOf (c1159 s) (c1065 s) lf.S) ((c1159 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c1159 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1159 s) (c1065 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1159vs0 s → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepA ++ [1001, 1081, 1082], g' j = g j := fun j hj =>
    hv j (.var j) (List.mem_append_right _ (keepS2V_mem j hj))
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS2_mem hs
  have hc := cond_of hl.2.1 hc1
  simp only [end40, SBool.eval, Sym.eval, cmp_eq, add_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  change BitVec.ofNat 64 40 + g 1004 ≠ g 1029 at hc
  refine edge_blk h hS hA rfl rfl rfl rfl rfl rfl (le_refl 7) hok (List.all_eq_true.mpr fun _ _ => rfl) hl hs
    fun σ L _ _ hq => ?_
  rw [← hg']
  obtain ⟨hSQ, -, hlt, hb, h1004, h33, h1013, h1020, h1029⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have hlen := len_lt h s
  have hb1 : (g 32).toNat + 1 < len a s := by
    rcases (by omega : (g 32).toNat + 1 < len a s ∨ (g 32).toNat + 1 = len a s) with h1 | h1
    · exact h1
    · refine absurd ?_ hc
      rw [h1004, h1029, ← h1, BitVec.add_comm, add_lit_add]
      congr 2
  have e31 : (g' 31).toNat = (g 32).toNat + 1 := by
    rw [hv 31 (.bin .add .W64 (.var 32) (.lit 1)) (by simp [w1159vs0])]
    show (g 32 + BitVec.ofNat 64 1).toNat = _
    exact toNat_add_lt' _ (by omega)
  have hne : sideBs a s ≠ [] := List.ne_nil_of_length_pos (show 0 < len a s by omega)
  have hTL := (hSQ.1.1.2 s hs hne).1
  have e1411 : g' 1411 = g' (1163 + 4 * s) + g' 31 * BitVec.ofNat 64 8 := by
    rw [hv 1411 (.bin .add .W64 (.var (1163 + 4 * s)) (.bin .mul .W64 (.bin .add .W64 (.var 32) (.lit 1)) (.lit 8)))
      (by simp [w1159vs0]), hk _ hkm.2.2.2.1, hv 31 (.bin .add .W64 (.var 32) (.lit 1)) (by simp [w1159vs0])]
    simp only [Sym.eval, add_eq, mul_eq]
    rfl
  have e1412 : g' 1412 = g' (ptrG s) + BitVec.ofNat 64 (40 * (g' 31).toNat) := by
    rw [hv 1412 (.bin .add .W64 (.lit 40) (.var 1004)) (by simp [w1159vs0]), hk _ hkm.1, e31]
    simp only [Sym.eval, add_eq]
    show BitVec.ofNat 64 40 + g 1004 = _
    rw [h1004, BitVec.add_comm, add_lit_add]
    congr 2
  have e1002 : (g' 1002).toNat = (g 1002).toNat + 1 := by
    rw [hv 1002 len1 (by simp [w1159vs0])]
    exact len1_toNat hlt hSQ.2.1.2.1
  refine ⟨(g' 31).toNat, g (1163 + 4 * s), by omega, hTL, by rw [e1411, hk _ hkm.2.2.2.1, mul8_ofNat],
    by rw [e1412, hk _ hkm.1, hp], al1065 e1411, ?_⟩
  refine ⟨hSQ.inc hlt hk hlow e1002, ?_, ?_, ?_, by omega, e1412, ?_, ?_⟩
  · rw [hv 32 (.var 1020) (by simp [w1159vs0])]; exact h1020
  · rw [hv 34 (.var 33) (by simp [w1159vs0]), hk _ hkm.2.2.1]; exact h33
  · rw [hv 1013 (.var 1013) (by simp [w1159vs0]), hk _ hkm.2.1]; exact h1013
  · rw [e1411, mul8_ofNat]
  · rw [hv 1029 (.var 1029) (by simp [w1159vs0]), hk _ hkm.1]; exact h1029

/-- **The store past a side's last block to the next side's head.** -/
theorem e1159_915 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
      (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1159 s) (.edge (c915 (s + 1)) 7 σo wo) lf = true)
    (hg : hasG (c1159 s) (c915 (s + 1)) [] w1159vs1 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1159 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 (s + 1))
      (BaseE rt S σ0 m0 a [] (c915 (s + 1)) (Q915 a (s + 1)))
      (gOf (sigmaOf (c1159 s) (c915 (s + 1)) lf.S) ((c1159 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c1159 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1159 s) (c915 (s + 1)) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1159vs1 → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepA ++ [1001, 1081, 1082], g' j = g j := fun j hj =>
    hv j (.var j) (List.mem_append_right _ (keepS2V_mem j hj))
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  refine edge_plain h hS hA rfl rfl (by rw [List.append_nil]; rfl) rfl rfl hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl fun σ L _ _ hq => ?_
  rw [← hg']
  obtain ⟨hSQ, -, hlt, -, -, -, -, h1020, -⟩ := hq
  have e1002 : (g' 1002).toNat = (g 1002).toNat + 1 := by
    rw [hv 1002 len1 (by simp [w1159vs1])]
    exact len1_toNat hlt hSQ.2.1.2.1
  refine ⟨hSQ.inc hlt hk hlow e1002, ?_, .inr (by omega), ?_⟩
  · rw [hv 1083 len1 (by simp [w1159vs1]), hv 1002 len1 (by simp [w1159vs1])]
  · rw [hv 32 (.var 1020) (by simp [w1159vs1])]; exact h1020

/-- **The store past the last side's last block to the levels' cut**: `scanM` on the blocks' buffer. -/
theorem e1159_1195 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 2)
      (BaseE rt S σ0 m0 a [] (c1159 2) (Q1159 a 2)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1159 2) (.edge c1195 7 σo wo) lf = true)
    (hg : hasG (c1159 2) c1195 [] w1159vs2 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1159 2).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1195 (BaseB rt S σ0 m0 a c1195 (QL scanM none))
      (gOf (sigmaOf (c1159 2) c1195 lf.S) ((c1159 2).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c1159 2).envAt k g st.data
  have hv : ∀ j v, (j, v) ∈ w1159vs2 → gOf (sigmaOf (c1159 2) c1195 lf.S) env j = v.eval env :=
    fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepA ++ [1001, 1081, 1082], gOf (sigmaOf (c1159 2) c1195 lf.S) env j = g j := fun j hj =>
    hv j (.var j) (List.mem_append_right _ (keepS2V_mem j hj))
  have hkm := keepS2_mem (s := 2) (by decide)
  have hl7 : c1195.rs.length = 7 := by rw [show c1195.rs = rsF from rfl, rsF_eq]; rfl
  refine At2.baseB (edge_stepE (XA := []) (XB := []) (ext := []) (bx := []) h hS hA
    (show (c1159 2).rs = rsF ++ [(1414, 88)] from rfl) rfl
    (show c1195.rs = rsF ++ [] from (List.append_nil _).symm)
    (by rw [show c1195.rs = rsF from rfl, rsF_eq]; decide) (by rw [hl7]; decide)
    (show c1195.bounds = alignF ++ [] from (List.append_nil _).symm) hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl fun σ L hs' _ hq => ⟨fun r b n h7 hb => (no_new hl7 h7 hb).elim,
      fun r hr => absurd hr List.not_mem_nil, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hl7 h7 hb).elim,
      fun _ hq => absurd (show _ ∈ ([] : List (Sym × Nat × Int)) from hq) List.not_mem_nil, fun q hq => (by cases hq),
        ?_⟩)
  obtain ⟨⟨-, hV, -⟩, -, hlt, -⟩ := hq
  have e1002 : (gOf (sigmaOf (c1159 2) c1195 lf.S) env 1002).toNat = (g 1002).toNat + 1 := by
    rw [hv 1002 len1 (by simp [w1159vs2])]
    exact len1_toNat hlt hV.2.1
  have hInL : InL L (g 1082) (88 * ((g 1002).toNat + 1)) := by
    rcases hV.mem with h0 | hx
    · omega
    · exact ⟨_, hx, le_refl _, by show (g 1082).toNat + _ ≤ (g 1082).toNat + 88 * (g 1081).toNat; omega⟩
  obtain ⟨ks, hlen, hscan⟩ := scanM_of (inBlk_mapped hs'.2.2.1) (fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1) hInL
  refine ⟨⟨g 1082, ks, hscan, hlen ▸ hInL, hk _ hkm.2.2.2.2.2.2, ?_, ?_⟩, fun j hj => by cases hj⟩
  · apply BitVec.eq_of_toNat_eq
    rw [hv 1083 len1 (by simp [w1159vs2]), BitVec.toNat_ofNat, hlen, ← hv 1002 len1 (by simp [w1159vs2]), e1002]
    have := hV.2.1
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hlen, e1002]
    have := hV.2.1
    omega


/-! ## The push (1138 to 1159) -/

omit [Host] in
theorem mul88_ofNat (x : BitVec 64) : x * BitVec.ofNat 64 88 = BitVec.ofNat 64 (88 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  generalize x.toNat = n
  omega

/-- **An edge to the store** (`c1159 s`, its region 7 the slot, born, a range of a block of `L`): given, after the
leaf, the slot within a block of `L`, its ghost `buf + 88 len` (1001, 1002) and `Q'`. -/
theorem edge_slot (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2} {XA : List Nat}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own))
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF) {s : Nat} {lf : Leaf}
    {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge (c1159 s) 7 σo wo) lf = true) (hmiss : missesR XA lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st')
    (hB : ∀ σ L, StateB rt σ0 m0 a σ L st'.data → RegOk σ0 S m0 A (entryB ++ XA) g L → Q σ L g st.data →
      (∃ x ∈ L, x.1.toNat ≤ (gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) 1414).toNat ∧
        (gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) 1414).toNat + 88 ≤ x.1.toNat + x.2) ∧
      gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) 1414 =
        gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) 1001 +
          gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) 1002 * BitVec.ofNat 64 88 ∧
      Q' σ L (gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s) (BaseE rt S σ0 m0 a [] (c1159 s) Q')
      (gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  set g' := gOf (sigmaOf A (c1159 s) lf.S) (A.envAt k g st.data) with hg'
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hrs : (c1159 s).rs = rsF ++ [(1414, 88)] := rfl
  have hl8 : (c1159 s).rs.length = 8 := by rw [hrs, rsF_eq]; rfl
  have hreg7 : ((c1159 s).regions g')[7]? = some (g' 1414, 88) := by rw [Cut.regions_get, hrs, rsF_eq]; rfl
  have hlen : ∀ {r b m}, ((c1159 s).regions g')[r]? = some (b, m) → r < 8 := fun {r b m} hb => by
    rw [Cut.regions_get] at hb
    exact Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by rw [hl8]; omega)] at hb
      cases hb
  have h0B : ((c1159 s).envAt k g' st'.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show ((c1159 s).regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlow 17 (by decide), base17 hA]
  refine edge_stepE (XB := []) (bx := [120, 1144, 1224, 2088].map fun o => alignFactAt 0 o 16) h hS hA hrsA hlabA hrs
    (by rw [hrs, rsF_eq]; rfl) (by rw [hl8]; rfl) rfl hok hmiss hl fun σ L hs' hreg hq => ?_
  obtain ⟨⟨x, hx, h1, h2⟩, hal, hq'⟩ := hB σ L hs' hreg hq
  have hb7 : ((c1159 s).envAt k g' st'.data).base 7 = g' 1414 := Env.base_eq hreg7
  refine ⟨fun r b n h7 hb => ?_, fun r hr => absurd hr List.not_mem_nil,
    fun r r2 b n b2 n2 h7 hne hx' hb hb2 _ => ?_, fun q hq => ?_, fun q hq => ?_, hq'⟩
  · obtain rfl : r = 7 := by have := hlen hb; omega
    rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr ⟨List.not_mem_nil, x, hx, h1, h2⟩
  · rcases hx' with hx' | ⟨h72, -⟩
    · exact absurd hx' List.not_mem_nil
    · have := hlen hb
      have := hlen hb2
      omega
  · simp only [c1159, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [eval_mkAdd64, eval_mkBin, Sym.eval, mul_eq, BitVec.ofInt_ofNat, BitVec.add_zero,
        BitVec.mul_one]
    · exact hal.symm
    · exact hal.symm
    · rw [BitVec.add_comm]; exact hal.symm
  · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨o, ho, rfl⟩ := hq
    exact alignFact_ok h hS h0B (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide)

/-- **At the push** (1138): `SQ`, the block's facts (RBP, ghost 31, the block; R12, 32, the weights' count). -/
def Q1138 (a : BalanceArgs) (s : Nat) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => SQ a L g ∧ BF a s 31 32 g

/-- **After `grow_one`** (1157): part A's facts and the blocks' `Vec` (`8(%rsp)` not yet its new buffer), its length
below its capacity, the block's facts. -/
def Q1157 (a : BalanceArgs) (s : Nat) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => PA a L g ∧ VecI a L g ∧ (g 1002).toNat < (g 1081).toNat ∧ BF a s 32 33 g

omit [Host] in
/-- The slot `buf + 88 len` of a `Vec` with room, its buffer `(buf, 88 cap)` a block of `L`, is within it. -/
theorem slot_in {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d L)
    {buf len cap : BitVec 64} (hx : (buf, 88 * cap.toNat) ∈ L) (hlt : len.toNat < cap.toNat) :
    ∃ x ∈ L, x.1.toNat ≤ (buf + len * BitVec.ofNat 64 88).toNat ∧
      (buf + len * BitVec.ofNat 64 88).toNat + 88 ≤ x.1.toNat + x.2 := by
  have hnw := (hB.2 _ hx).2.1.2.1
  unfold NoWrap at hnw
  simp only at hnw
  have e : (buf + len * BitVec.ofNat 64 88).toNat = buf.toNat + 88 * len.toNat := by
    rw [mul88_ofNat]; exact toNat_add_lt' _ (by omega)
  exact ⟨_, hx, by rw [e]; simp only; omega, by rw [e]; simp only; omega⟩

omit [Host] in
theorem BF.shift {s : Nat} {g g' : Nat → BitVec 64} (h : BF a s 31 32 g) (h32 : g' 32 = g 31) (h33 : g' 33 = g 32)
    (hk : ∀ j ∈ keepB, g' j = g j) (hp : g' (ptrG s) = g (ptrG s)) (h1240 : g' (1240 + 8 * s) = g (1240 + 8 * s))
    (h1239 : g' (1239 + 8 * s) = g (1239 + 8 * s)) : BF a s 32 33 g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by rw [h32]; exact h1, by rw [hk 1004 (by decide), hp, h32]; exact h2, by rw [h33, h1240]; exact h3,
    by rw [hk 1013 (by decide), h1239]; exact h4, by rw [hk 1020 (by decide)]; exact h5,
    by rw [hk 1029 (by decide), hp]; exact h6⟩

omit [Host] in
/-- **The slot `buf + 88 len` misses the weights' blocks**: the buffer `(buf, 88 cap)` and a weights' block
`(w, 384)` are blocks of `L`, different as `384` is no multiple of `88`, so apart; no byte of the weights' block is
in the slot's first `88` bytes. -/
theorem slot_miss_wts {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d L)
    {buf len cap w p : BitVec 64} (hx : (buf, 88 * cap.toNat) ∈ L) (hlt : len.toNat < cap.toNat)
    (hw : (w, 384) ∈ L) {i : Nat} (hi : i < 384) (hp : p = w + BitVec.ofNat 64 i) {lo up : Nat} (hup : up ≤ 88)
    (h1 : (buf + len * BitVec.ofNat 64 88).toNat + lo ≤ p.toNat)
    (h2 : p.toNat < (buf + len * BitVec.ofNat 64 88).toNat + up) : False := by
  have hnw := (hB.2 _ hx).2.1.2.1
  have hnw' := (hB.2 _ hw).2.1.2.1
  have hne : (buf, 88 * cap.toNat) ≠ (w, 384) := fun he => by
    have := congrArg Prod.snd he
    simp only at this
    omega
  have hap := pw_apart hB.1 hx hw hne
  unfold NoWrap at hnw hnw'
  unfold Apart at hap
  simp only at hnw hnw' hap
  have e : (buf + len * BitVec.ofNat 64 88).toNat = buf.toNat + 88 * len.toNat := by
    rw [mul88_ofNat]; exact toNat_add_lt' _ (by omega)
  have ep : p.toNat = w.toNat + i := by rw [hp]; exact toNat_add_lt' _ (by omega)
  omega

/-- **The push with room to the store.** -/
theorem e1138_1159 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
      (BaseE rt S σ0 m0 a [8] (c1138 s) (Q1138 a s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1138 s) (.edge (c1159 s) 7 σo wo) lf = true) (hmiss : missesR [8] lf = true)
    (hc1 : condIn fullV true lf = true) (hg : hasG (c1138 s) (c1159 s) [] w1138vs0 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1138 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s) (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a s))
      (gOf (sigmaOf (c1138 s) (c1159 s) lf.S) ((c1138 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c1138 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1138 s) (c1159 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1138vs0 → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, g' j = g j := fun j hj => hv j (.var j) (by
    simp only [w1138vs0, List.mem_append, keepSV_mem j hj, or_true])
  have hkB : ∀ j ∈ keepB, g' j = g j := fun j hj => hv j (.var j) (by
    have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
    simp only [w1138vs0, keepBV, List.mem_append, this, true_or, or_true])
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  have hc := cond_of hl.2.1 hc1
  simp only [fullV, SBool.eval, Sym.eval, cmp_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  change g 1002 ≠ g 1081 at hc
  refine edge_slot h hS hA rfl rfl hok hmiss hl fun σ L hs' _ hq => ?_
  rw [← hg']
  obtain ⟨hSQ, hBF⟩ := hq
  have hlt : (g 1002).toNat < (g 1081).toNat := by
    have := hSQ.2.1.1
    rcases Nat.lt_or_eq_of_le this with h1 | h1
    · exact h1
    · exact absurd (BitVec.eq_of_toNat_eq h1) hc
  have hx := hSQ.2.1.mem.resolve_left (by omega)
  have e1414 : g' 1414 = g 1082 + g 1002 * BitVec.ofNat 64 88 := by
    rw [hv 1414 (slot 1001) (by simp [w1138vs0])]
    show g 1001 + g 1002 * BitVec.ofNat 64 88 = _
    rw [hSQ.2.2]
  have hsl : g' 1414 = g' 1001 + g' 1002 * BitVec.ofNat 64 88 := by
    rw [e1414, hk 1001 (by simp [keepS]), hk 1002 (by simp [keepS]), hSQ.2.2]
  refine ⟨by rw [e1414]; exact slot_in hs'.2.2.1 hx hlt, hsl, hSQ.keep hk hlow, hsl, ?_,
    hBF.shift (hv 32 (.var 31) (by simp [w1138vs0])) (hv 33 (.var 32) (by simp [w1138vs0])) hkB (hk _ hkm.1)
      (hk _ hkm.2.2.2.1) (hk _ hkm.2.2.1)⟩
  rw [hk 1002 (by simp [keepS]), hk 1081 (by simp [keepS])]; exact hlt

/-- **After `grow_one` to the store**: `8(%rsp)` the new buffer. -/
theorem e1157_1159 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1157 s)
      (BaseE rt S σ0 m0 a [] (c1157 s) (Q1157 a s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1157 s) (.edge (c1159 s) 7 σo wo) lf = true)
    (hg : hasG (c1157 s) (c1159 s) [] w1157vs lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1157 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s) (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a s))
      (gOf (sigmaOf (c1157 s) (c1159 s) lf.S) ((c1157 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c1157 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1157 s) (c1159 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1157vs → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepA ++ [1002, 1081, 1082], g' j = g j := fun j hj => hv j (.var j) (by
    have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
    simp only [w1157vs, List.mem_append, this, or_true])
  have hkB : ∀ j ∈ keepB, g' j = g j := fun j hj => hv j (.var j) (by
    have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
    simp only [w1157vs, keepBV, List.mem_append, this, true_or, or_true])
  have hkA : ∀ j ∈ keepA, g' j = g j := fun j hj => hk j (List.mem_append_left _ hj)
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have e : ∀ j ∈ [1002, 1081, 1082], g' j = g j := fun j hj => hk j (List.mem_append_right _ hj)
  have e1001 : g' 1001 = g 1082 := hv 1001 (.var 1082) (by simp [w1157vs])
  refine edge_slot h hS hA (List.append_nil _).symm rfl hok (List.all_eq_true.mpr fun _ _ => rfl) hl
    fun σ L hs' _ hq => ?_
  rw [← hg']
  obtain ⟨hPA, hV, hlt, hBF⟩ := hq
  have hx := hV.mem.resolve_left (by omega)
  have e1414 : g' 1414 = g 1082 + g 1002 * BitVec.ofNat 64 88 := hv 1414 (slot 1082) (by simp [w1157vs])
  obtain ⟨-, hc, h3⟩ := hV
  refine ⟨by rw [e1414]; exact slot_in hs'.2.2.1 hx hlt, by rw [e1414, e1001, e 1002 (by simp)],
    ⟨hPA.keep (fun x hx => hx) hkA hlow, ?_, by rw [e1001, e 1082 (by simp)]⟩, by rw [e1414, e1001, e 1002 (by simp)],
    by rw [e 1002 (by simp), e 1081 (by simp)]; exact hlt, ?_⟩
  · unfold VecI
    rw [e 1002 (by simp), e 1081 (by simp), e 1082 (by simp)]
    exact ⟨hlt.le, hc, h3.imp_right fun ⟨L1, L2, hL, hP⟩ => ⟨L1, L2, hL, hP.keep (fun x hx => hx) hkA hlow⟩⟩
  · obtain ⟨hA1, hA2, -, hA4⟩ := keepA_mem hs
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hBF
    have e32 : g' 32 = g 32 := hv 32 (.var 32) (by simp [w1157vs])
    refine ⟨by rw [e32]; exact h1, by rw [hkB 1004 (by decide), hkA _ hA1, e32]; exact h2,
      by rw [hv 33 (.var 33) (by simp [w1157vs]), hkA _ hA4]; exact h3,
          by rw [hkB 1013 (by decide), hkA _ hA2]; exact h4,
      by rw [hkB 1020 (by decide)]; exact h5, by rw [hkB 1029 (by decide), hkA _ hA1]; exact h6⟩

/-- **`WQB` across an edge whose leaf writes only the frame**, `β`'s ghosts kept (`hβ`). -/
theorem At2.wqbF (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A B : Cut2} {XA XB : List Nat}
    {s : Nat} {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A (WQB a s Q)) g st (rtRel σ0.own))
    (F : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B Q') g' st' (rtRel σ0.own))
    (hQW : ∀ σ L g d, Q σ L g d → ∀ s < 3, (g (1239 + 8 * s), 384) ∈ L)
    {lf : Leaf} {p : Nat} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge B p σo wo) lf = true) (hlimA : (limOf lf.S).all (fun q => !XA.contains q.1) = true)
    (hl : lf.Holds (A.envAt k g st.data) k st') (hfo : (limOf lf.S).all (·.1 == 0) = true)
    (hkw : ∀ j ∈ wvG, g' j = g j) (hβ : LimbsAt (betaOf a s) g 1142 → LimbsAt (betaOf a s) g' 1142) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQB a s Q')) g' st' (rtRel σ0.own) :=
  At2.wqb (At2.wqF h hS (At2.unwqb hA).1 F hQW hok hlimA hl hfo hkw) (hβ (At2.unwqb hA).2)

/-! ## The walks -/

/-- `grow_one`'s call from `c1138 s`, back at `c1157 s`. -/
def call1138 (s : Nat) : CallB :=
  { B := c1157 s, p := 7, res := [], clim := [(0, 656, 680)], resM := [(0, 656, 1081), (0, 664, 1082)] }

/-- A call leaf returns at its cut's return cut. -/
theorem ret_call {A : Cut2} {c : CallB} {lf : Leaf} (hok : leafOk A (.callTo c) lf = true) (hr : A.ret = c.B.i)
    (g : Nat → BitVec 64) (d : MachineData) : lf.stop.RetOk (A.envAt k g d) k := by
  unfold leafOk at hok
  simp only [Bool.and_eq_true] at hok
  have h1 := hok.1.1.1.1
  cases hst : lf.stop <;> rw [hst] at h1 <;> simp only [beq_iff_eq, Bool.false_eq_true] at h1
  all_goals (show (Host.addrOf (k + A.ret)).toBitVec = _; rw [hr, h1])

omit [Host] in
theorem walk1138 : ∀ s < 3, ∃ l1 l2, run code jumpTargets cutsC (c1138 s).i (c1138 s).S = some [l1, l2] ∧
    walkB (c1138 s) [.edge (c1159 s) 7, .callTo (call1138 s)] [l1, l2] = true ∧
    leavesOk (w1138chk s) [l1, l2] = true
  | 0, _ => by
    have h1 := w1138_0_ok; have h2 := w1138_chk0; rw [w1138_0] at h1 h2; exact ⟨_, _, w1138_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1138_1_ok; have h2 := w1138_chk1; rw [w1138_1] at h1 h2; exact ⟨_, _, w1138_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1138_2_ok; have h2 := w1138_chk2; rw [w1138_2] at h1 h2; exact ⟨_, _, w1138_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

omit [Host] in
theorem walk1157 : ∀ s < 3, ∃ l1, run code jumpTargets cutsC (c1157 s).i (c1157 s).S = some [l1] ∧
    walkB (c1157 s) [.edge (c1159 s) 7] [l1] = true ∧ leavesOk (w1157chk s) [l1] = true
  | 0, _ => by
    have h1 := w1157_0_ok; have h2 := w1157_chk0; rw [w1157_0] at h1 h2; exact ⟨_, w1157_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1157_1_ok; have h2 := w1157_chk1; rw [w1157_1] at h1 h2; exact ⟨_, w1157_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1157_2_ok; have h2 := w1157_chk2; rw [w1157_2] at h1 h2; exact ⟨_, w1157_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

/-- The ghosts the store's last leaf gives the next side's head or the levels' cut. -/
def vsN (s : Nat) : List (Nat × Sym) := if s = 2 then w1159vs2 else w1159vs1

omit [Host] in
theorem walk1159 : ∀ s < 3, ∃ l1 l2, run code jumpTargets cutsC (c1159 s).i (c1159 s).S = some [l1, l2] ∧
    walkB (c1159 s) [.edge (c1065 s) 7, .edge (nxt s) 7] [l1, l2] = true ∧
    leavesOk (w1159chk s (nxt s) (vsN s)) [l1, l2] = true
  | 0, _ => by
    have h1 := w1159_0_ok; have h2 := w1159_chk0; rw [w1159_0] at h1 h2; exact ⟨_, _, w1159_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1159_1_ok; have h2 := w1159_chk1; rw [w1159_1] at h1 h2; exact ⟨_, _, w1159_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1159_2_ok; have h2 := w1159_chk2; rw [w1159_2] at h1 h2; exact ⟨_, _, w1159_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

/-- **The store's writes miss the weights' blocks** but in the frame: a write the frame's (region 0) or the slot's
(region 7, `buf + 88 len`, within the blocks' buffer). -/
theorem store_miss_wts {s : Nat} {σ σ' : RtState} {d d' : MachineData} {L : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} (hB : Blocks σ0 m0 σ d L) (hq : Q1159 a s σ' L g d') {lf : Leaf}
    (hlim : limB (c1159 s) (limOf lf.S) = true) (hon : onlyR 7 lf = true) {q : Nat × Nat × Nat}
    (hq' : q ∈ limOf lf.S) {dd : MachineData} :
    q.1 = 0 ∨ ∀ t < 3, ∀ i < 384, ¬InLim ((c1159 s).envAt k g dd) [q] (g (1239 + 8 * t) + BitVec.ofNat 64 i) := by
  have hq7 := List.all_eq_true.mp hon q hq'
  simp only [Bool.or_eq_true, beq_iff_eq] at hq7
  refine hq7.imp_right fun h7 t ht i hi ⟨q', hq'', b, sz, hb, h1, h2⟩ => ?_
  rw [List.mem_singleton] at hq''
  subst q'
  have hsz := List.all_eq_true.mp (limOkE_of (X := []) hlim (List.all_eq_true.mpr fun _ _ => rfl)) q hq'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz
  have hs7 : sizeAt (c1159 s).toCut q.1 = 88 := by rw [h7]; rfl
  rw [hs7] at hsz
  have hb' : ((c1159 s).regions g)[7]? = some (b, sz) := by rw [← h7]; exact hb
  rw [Cut.regions_get, show (c1159 s).rs = rsF ++ [(1414, 88)] from rfl, rsF_eq] at hb'
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  obtain ⟨hSQ, hsl, hlt, -⟩ := hq
  rw [hsl, hSQ.2.2] at h1 h2
  exact slot_miss_wts hB (hSQ.2.1.mem.resolve_left (by omega)) hlt (hSQ.wts t ht) hi rfl hsz.2 h1 h2

/-! ## The steps -/

/-- **The push**: with room, at the store; full, `grow_one`'s call leaf (`R`). -/
theorem step_c1138 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
      (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a s (Q1138 a s))) g st (rtRel σ0.own)) {R : MachineState → Prop}
    (hgrow : ∀ {lf : Leaf}, leafOk (c1138 s) (.callTo (call1138 s)) lf = true → missesR [8] lf = true →
      condIn fullV false lf = true → hasG (c1138 s) (c1157 s) [1081, 1082] w1138vs1 lf = true →
      frameOnly lf = true →
      ∀ st1, lf.Holds ((c1138 s).envAt k g st.data) k st1 → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) (fun st' => R st' ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
        (BaseE rt S σ0 m0 a [] (c1159 s) (WQB a s (Q1159 a s))) g' st' (rtRel σ0.own)) st := by
  obtain ⟨l1, l2, hrun, hw, hc⟩ := walk1138 s hs
  simp only [walkB, leavesOk, w1138chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨⟨⟨⟨m1, c1⟩, g1⟩, f1⟩, ⟨⟨⟨m2, c2⟩, g2⟩, f2⟩⟩ := hc
  exact At2.walk hp hA hrun ⟨ret_edge h1 _ _, ret_call h2 rfl _ _, trivial⟩
    ⟨fun st' hl => .done _ (.inr ⟨_, At2.wqbF h hS hA (fun hA0 => e1138_1159 h hS hs hA0 h1 m1 c1 g1 hl)
       (fun _ _ _ _ hq => hq.1.wts) h1 m1 hl f1
       (wv_keep g1 fun j hj => by simp only [w1138vs0, List.mem_append, keepSV_mem _ (keepA_sub _ hj), or_true])
       (beta_keep g1 (by simp [w1138vs0, keepBV, keepB]) (by simp [w1138vs0, keepBV, keepB])
         (by simp [w1138vs0, keepBV, keepB]))⟩),
     fun st1 hl => (hgrow h2 m2 c2 g2 f2 st1 hl).mono fun _ h => .inl h, trivial⟩

/-- **After `grow_one`**: at the store. -/
theorem step_c1157 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1157 s)
      (BaseE rt S σ0 m0 a [] (c1157 s) (WQB a s (Q1157 a s))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
        (BaseE rt S σ0 m0 a [] (c1159 s) (WQB a s (Q1159 a s))) g' st' (rtRel σ0.own)) st := by
  obtain ⟨l1, hrun, hw, hc⟩ := walk1157 s hs
  simp only [walkB, leavesOk, w1157chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  exact At2.walk hp hA hrun ⟨ret_edge hw _ _, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, At2.wqbF h hS hA (fun hA0 => e1157_1159 h hS hs hA0 hw hc.1 hl)
       (fun _ _ _ _ hq t ht => (hq.1.2 t ht).2.2.1) hw (List.all_eq_true.mpr fun _ _ => rfl) hl hc.2
       (wv_keep hc.1 fun j hj => by
         have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) (List.mem_append_left [1002, 1081, 1082] hj)
         simp only [w1157vs, List.mem_append, this, or_true])
       (beta_keep hc.1 (by simp [w1157vs, keepBV, keepB]) (by simp [w1157vs, keepBV, keepB])
         (by simp [w1157vs, keepBV, keepB]))⟩, trivial⟩

/-- **The store**: the next block's head, or the last leaf (`R`: the next side's head or the levels' cut). -/
theorem step_c1159 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
      (BaseE rt S σ0 m0 a [] (c1159 s) (WQB a s (Q1159 a s))) g st (rtRel σ0.own)) {R : MachineState → Prop}
    (hnext : ∀ {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)},
      leafOk (c1159 s) (.edge (nxt s) 7 σo wo) lf = true → hasG (c1159 s) (nxt s) [] (vsN s) lf = true →
      onlyR 7 lf = true → ∀ st', lf.Holds ((c1159 s).envAt k g st.data) k st' → R st') :
    Eventually (step1 Host.exe) (fun st' => R st' ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
        (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a s (Q1065 a s))) g' st' (rtRel σ0.own)) st := by
  obtain ⟨l1, l2, hrun, hw, hc⟩ := walk1159 s hs
  simp only [walkB, leavesOk, w1159chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨⟨⟨c1, g1⟩, o1⟩, ⟨⟨-, g2⟩, o2⟩⟩ := hc
  obtain ⟨hAw, hβ⟩ := At2.unwqb hA
  exact At2.walk hp hA hrun ⟨ret_edge h1 _ _, ret_edge h2 _ _, trivial⟩
    ⟨fun st' hl => .done _ (.inr ⟨_, At2.wqb (At2.wq h hS hAw (fun hA0 => e1159_1065 h hS hs hA0 h1 c1 g1 hl)
       (fun _ _ _ _ hq => hq.1.wts) h1 (List.all_eq_true.mpr fun _ _ => rfl) hl
       (fun σ L hst _ hq q hq' => store_miss_wts hst.2.2.1 hq (leafOk_edge_low h1).1 o1 hq')
       (wv_keep g1 fun j hj => List.mem_append_right _ (keepS2V_mem _ (List.mem_append_left _ hj))))
       (beta_keep g1 (by simp [w1159vs0]) (by simp [w1159vs0]) (by simp [w1159vs0]) hβ)⟩),
     fun st' hl => .done _ (.inl (hnext h2 g2 o2 st' hl)), trivial⟩


/-! ## The block's head (1065) -/

/-- Side `s`'s block `b`. -/
def blkOf (a : BalanceArgs) (s b : Nat) : ProverAsm.Model.Bus.Balance.Block := (sideBs a s).getD b default

/-- **After the terms' `malloc`** (1094): `SQ`; the block's facts (RBP, ghost 32, the block; R12, 33, the weights'
count), region 7 (1412) the block; R15 (35) its coordinates' count `n`, between 1 and `r9max`, R14 (34) `48 n`;
RAX (31) null or the newest block of `L`, `48 n` bytes, `SQ` on the blocks before it; the constant part at
`2080(%rsp)` (ghosts 1260 to 1262) the side's `β`. -/
def Q1094 (a : BalanceArgs) (s : Nat) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => SQ a L g ∧ BF a s 32 33 g ∧ g 1412 = g 1004 ∧
    (g 35).toNat = (blkOf a s (g 32).toNat).coords.length ∧ 1 ≤ (g 35).toNat ∧ (g 35).toNat ≤ r9max ∧
    g 34 = BitVec.ofNat 64 (48 * (g 35).toNat) ∧
      (g 31 = 0 ∨ ∃ L', L = (g 31, 48 * (g 35).toNat) :: L' ∧ SQ a L' g) ∧ LimbsAt (betaOf a s) g 1260

/-- **Block `b`'s coordinates' count**, read through a region at it. -/
theorem ncoords {env : Env} (hin : a.InputsAt m0 env.mem0) {s b : Nat} (hs : s < 3) (hb : b < len a s) {r : Nat}
    (h8 : env.base r = sideP m0 s + BitVec.ofNat 64 (40 * b)) :
    env.load r 16 8 = BitVec.ofNat 64 (blkOf a s b).coords.length ∧ (blkOf a s b).coords.length < 2 ^ 64 := by
  have hblk := side_blocks hin hs
  obtain ⟨⟨p, ⟨cap, -, -, h16, -⟩, -⟩, -, -⟩ := hblk b hb
  have e : blkOf a s b = (sideBs a s)[b] := by
    unfold blkOf; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  rw [e]
  refine ⟨ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize ?_, h16.1⟩
  rw [h8]
  exact h16

/-- A panic leaf is at a stop. -/
theorem stop_ok (hp : Placed code k) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel σ0.own))
    (h0 : A.rs[0]? = some (17, fsz + 72)) {lf : Leaf} (hok : leafOk A .stop lf = true) {st' : MachineState}
    (hl : lf.Holds (A.envAt k g st.data) k st') : Eventually (step1 Host.exe) AtStop st' := by
  unfold leafOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨h1, h2⟩ := hok
  have hst := hl.2.2
  split at h1
  · rename_i d hd
    rw [hd] at hst
    exact stop_leaf hp hA h0 hl.1 h2 (List.contains_iff_mem.mp h1) hst
  · cases h1

/-- A panic leaf returns nowhere. -/
theorem ret_stop {A : Cut2} {lf : Leaf} (hok : leafOk A .stop lf = true) (env : Env) (k : Nat) :
    lf.stop.RetOk env k := by
  unfold leafOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨h1, -⟩ := hok
  split at h1
  · rename_i d hd; rw [hd]; trivial
  · cases h1

/-- **`c1138`'s aliases**: as `c1065`'s, and `32(%rsp)` region 8's base. -/
theorem al1138 {s : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h1411 : g 1411 = g (1163 + 4 * s) + g 31 * BitVec.ofNat 64 8) (h1004 : g 1004 = g 1412) :
    ∀ q ∈ (c1138 s).aliases, q.1.eval ((c1138 s).envAt k g d) =
      ((c1138 s).envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb7 : ((c1138 s).envAt k g d).base 7 = g 1411 :=
    Env.base_eq (show ((c1138 s).regions g)[7]? = some (g 1411, 8) by rw [Cut.regions_get]; rfl)
  have hb8 : ((c1138 s).envAt k g d).base 8 = g 1412 :=
    Env.base_eq (show ((c1138 s).regions g)[8]? = some (g 1412, 40) by rw [Cut.regions_get]; rfl)
  intro q hq
  simp only [c1138, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [eval_mkAdd64, eval_mkBin, hb7, BitVec.ofInt_ofNat, BitVec.add_zero, mul_eq, h1411]; rfl
  · rw [eval_mkAdd64, eval_mkBin, hb7, BitVec.ofInt_ofNat, BitVec.add_zero, mul_eq, h1411, BitVec.add_comm]; rfl
  · show g 1004 = _
    rw [hb8, BitVec.ofInt_ofNat, BitVec.add_zero, h1004]

/-- **A block with no coordinates to its push** (1065 to 1138). -/
theorem e1065_1138 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
      (BaseE rt S σ0 m0 a [8] (c1065 s) (Q1065 a s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1065 s) (.edge (c1138 s) 8 σo wo) lf = true) (hmiss : missesR [8] lf = true)
    (hg : hasG (c1065 s) (c1138 s) [] w1065vs0 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1065 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s) (BaseE rt S σ0 m0 a [8] (c1138 s) (Q1138 a s))
      (gOf (sigmaOf (c1065 s) (c1138 s) lf.S) ((c1065 s).envAt k g st.data)) st' (rtRel σ0.own) := by
  set env := (c1065 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1065 s) (c1138 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1065vs0 → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, g' j = g j := fun j hj => hv j (.var j) (List.mem_append_right _ (keepSV_mem j hj))
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  have hb8 : env.base 8 = g 1412 :=
    Env.base_eq (show ((c1065 s).regions g)[8]? = some (g 1412, 40) by rw [Cut.regions_get]; rfl)
  have e1004 : g' 1004 = g 1412 := by
    rw [hv 1004 (.ptr 8 0) (by simp [w1065vs0])]
    show env.base 8 + BitVec.ofInt 64 0 = _
    rw [hb8, BitVec.ofInt_ofNat, BitVec.add_zero]
  have e1412 : g' 1412 = g 1412 := by
    rw [hv 1412 (.ptr 8 0) (by simp [w1065vs0])]
    show env.base 8 + BitVec.ofInt 64 0 = _
    rw [hb8, BitVec.ofInt_ofNat, BitVec.add_zero]
  have e31 : g' 31 = g 31 := hv 31 (.var 31) (by simp [w1065vs0])
  have e1411 : g' 1411 = g 1411 := hv 1411 (.var 1411) (by simp [w1065vs0])
  refine edge_blk h hS hA rfl rfl rfl rfl rfl rfl (by decide) hok hmiss hl hs fun σ L _ _ hq => ?_
  rw [← hg']
  obtain ⟨hSQ, h32, h34, h1013, hb, h1412, h1411, h1029⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have hne : sideBs a s ≠ [] := List.ne_nil_of_length_pos (show 0 < len a s by omega)
  refine ⟨(g 31).toNat, g (1163 + 4 * s), hb, (hSQ.1.1.2 s hs hne).1, by rw [e1411, h1411],
    by rw [e1412, h1412, hp], al1138 (by rw [e1411, h1411, hk _ hkm.2.2.2.2.1, e31, mul8_ofNat]) (by rw [e1004, e1412]),
    hSQ.keep hk hlow, ?_⟩
  refine ⟨by rw [e31]; exact hb, by rw [e1004, h1412, hk _ hkm.1, e31],
    by rw [hv 32 (.var 34) (by simp [w1065vs0]), hk _ hkm.2.2.2.1]; exact h34,
    by rw [hv 1013 (.var 1013) (by simp [w1065vs0]), hk _ hkm.2.2.1]; exact h1013,
    by rw [hv 1020 (.var 32) (by simp [w1065vs0])]; exact h32,
    by rw [hv 1029 (.var 1029) (by simp [w1065vs0]), hk _ hkm.1]; exact h1029⟩


/-- The terms' `malloc` from `c1065 s`: `48 n` bytes for the block's `n` coordinates, back at `c1094 s`. -/
def call1065 (s : Nat) : CallB :=
  { B := c1094 s, p := 8, res := [(.rax, 31)], args := [(.rdi, mul48 (.load 8 16 8))] }

omit [Host] in
theorem mul48_toNat (x : BitVec 64) (h : x.toNat ≤ r9max) :
    (BinOp.apply .add .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 4))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2))).toNat =
      48 * x.toNat := by
  unfold r9max at h
  have h16 := shl4_apply x (by omega)
  rw [add_eq, mul_eq, BitVec.toNat_add, BitVec.toNat_mul, h16, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 * x.toNat * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16 * x.toNat + 16 * x.toNat * 2 < 2 ^ 64)]
  omega

/-- **The terms' `malloc`** (1065 to 1094): `48 n` bytes, `n` the block's coordinates, between 1 and `r9max`. -/
theorem e1065_1094 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {s : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA' : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
      (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a s (Q1065 a s))) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk (c1065 s) (.callTo (call1065 s)) lf = true) (hmiss : missesR [8] lf = true)
    (hfo : frameOnly lf = true)
    (hc1 : condIn (.cmp .eq .W64 (.bin .and .W64 (.load 8 16 8) (.load 8 16 8)) (.lit 0)) false lf = true)
    (hc2 : condIn (.and (.not (.cmp .ult .W64 (.load 8 16 8) (.var 32))) (.not (.cmp .eq .W64 (.load 8 16 8)
      (.var 32))))
      false lf = true)
    (hg : hasG (c1065 s) (c1094 s) [31] w1065vs1 lf = true)
    {st1 : MachineState} (hl : lf.Holds ((c1065 s).envAt k g st.data) k st1) (hstop : lf.stop = .call "malloc" 1094) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1094 s)
      (BaseE rt S σ0 m0 a [7] (c1094 s) (WQB a s (Q1094 a s))) g' st2 (rtRel σ0.own)) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hA, hβ⟩ := At2.unwqb hA'
  set env := (c1065 s).envAt k g st.data
  obtain ⟨-, hargs, σ, L, hst, -, hq, -⟩ := hA.p
  obtain ⟨hSQ, h32, h34, h1013, hb, h1412, h1411, h1029⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have hb8 : env.base 8 = g 1412 :=
    Env.base_eq (show ((c1065 s).regions g)[8]? = some (g 1412, 40) by rw [Cut.regions_get]; rfl)
  obtain ⟨hn, hn64⟩ := ncoords (r := 8) (h.stable env.mem0 hst.2.2.2) hs hb (by rw [hb8, h1412, hp])
  set n := (blkOf a s (g 31).toNat).coords.length with hn'
  have hnn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hc1' := cond_of hl.2.1 hc1
  have hc2' := cond_of hl.2.1 hc2
  simp only [SBool.eval, Sym.eval, cmp_eq, cmp_ult, ProverAsm.Bus.X64.LayoutOf.DyingNext.and_self] at hc1' hc2'
  change (env.load 8 16 8 == BitVec.ofNat 64 0) = false at hc1'
  change (!decide ((env.load 8 16 8).toNat < (g 32).toNat) && !(env.load 8 16 8 == g 32)) = false at hc2'
  rw [hn] at hc1' hc2'
  have h1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hc1'; exact absurd hc1' (by decide)
    · exact h0
  have h2 : n ≤ r9max := by
    rw [h32] at hc2'
    have hr : (BitVec.ofNat 64 r9max).toNat = r9max := by unfold r9max; rfl
    by_contra hc
    have hlt : r9max < n := by omega
    have : (!decide ((BitVec.ofNat 64 n).toNat < (BitVec.ofNat 64 r9max).toNat) &&
        !(BitVec.ofNat 64 n == BitVec.ofNat 64 r9max)) = true := by
      rw [hnn, hr]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne]
      refine ⟨by omega, fun he => ?_⟩
      have := congrArg BitVec.toNat he
      rw [hnn, hr] at this
      omega
    rw [this] at hc2'
    exact absurd hc2' (by decide)
  have hrdi : (reg st1.data .rdi).toNat = 48 * n := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi)
      (v := mul48 (.load 8 16 8)) List.mem_cons_self)]
    show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 8 16 8) (BitVec.ofNat 64 4))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.load 8 16 8) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2))).toNat
        = _
    rw [hn, mul48_toNat _ (by rw [hnn]; exact h2), hnn]
  obtain ⟨-, hlow, hex, -⟩ := leafOk_call_low hok
  have hB : (call1065 s).B = c1094 s := rfl
  refine (alloc_stepE (XB := [7]) h hSr hA rfl rfl hok hmiss hl hstop (show 7 ≤ 8 by decide) rfl
    (show (c1094 s).rs = rsF ++ [(1412, 40)] from rfl)
      (by rw [hB, show (c1094 s).rs = rsF ++ [(1412, 40)] from rfl, rsF_eq]; rfl)
    (by rw [hB, show (c1094 s).rs = rsF ++ [(1412, 40)] from rfl, rsF_eq]; rfl) rfl
    (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ ProverAsm.Runtime.CallRule m)
    (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat) Host.refuses) ∧ m'.df = false)
    (fun σ => hmal σ) (fun _ h1 h2 => ⟨h1, by rw [hrdi]; omega, h2⟩) (n := 48 * n) (by omega) (al := MallocAligned
      (48 * n))
    (fun _ _ hq => by rw [hrdi] at hq; exact hq) ?_).mono fun _ h => ⟨_, h⟩
  intro st2 σ' σ1 L' hs1 hreg' hq' hs2 hkeep _
  set g' := (call1065 s).ghosts (c1065 s) lf.S env st2.data with hg'
  have hv : ∀ j v, (j, v) ∈ w1065vs1 → j ≠ 31 → g' j = v.eval env :=
    fun j v hj h31 => gC_hasG hg (by simp [call1065, Ne.symm h31]) _ _ hj
  have hlo : ∀ j < 31, g' j = g j := fun j hj => gC_low hlow hex _ _ hj
  have hk : ∀ j ∈ keepS, g' j = g j := fun j hj => hv j (.var j) (List.mem_append_right _ (keepSV_mem j hj))
    (by intro he; subst he; revert hj; decide)
  have hkm := keepS_mem hs
  obtain ⟨⟨hSQ', h32', h34', h1013', hb', h1412', h1411', h1029'⟩, hwv⟩ := hq'
  have e1412 : g' 1412 = g 1412 := hv 1412 (.var 1412) (by simp [w1065vs1]) (by decide)
  have e1004 : g' 1004 = g 1412 := by
    rw [hv 1004 (.ptr 8 0) (by simp [w1065vs1]) (by decide)]
    show env.base 8 + BitVec.ofInt 64 0 = _
    rw [hb8, BitVec.ofInt_ofNat, BitVec.add_zero]
  have e35 : g' 35 = BitVec.ofNat 64 n := by
    rw [hv 35 (.load 8 16 8) (by simp [w1065vs1]) (by decide)]; exact hn
  have e32 : g' 32 = g 31 := hv 32 (.var 31) (by simp [w1065vs1]) (by decide)
  have h0B : ((c1094 s).envAt k g' st2.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show ((c1094 s).regions _)[0]? = _
    rw [Cut.regions_get, show (c1094 s).rs = rsF ++ [(1412, 40)] from rfl, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlo 17 (by decide), base17 hA]
  have hreg7 : ((c1094 s).regions g')[7]? = some (g 1412, 40) := by
    rw [Cut.regions_get, show (c1094 s).rs = rsF ++ [(1412, 40)] from rfl, rsF_eq, ← e1412]; rfl
  have hlen : ∀ {r b m}, ((c1094 s).regions g')[r]? = some (b, m) → r < 8 := fun {r b m} hb => by
    rw [Cut.regions_get] at hb
    exact Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by rw [show (c1094 s).rs = rsF ++ [(1412, 40)] from rfl, rsF_eq]; simp; omega)] at hb
      cases hb
  obtain ⟨hnw, hin⟩ := side_range h hs (o := 40 * (g 31).toNat) (n := 40) (by decide) (by omega)
  rw [← hp, ← h1412] at hnw hin
  refine ⟨fun r b' m h7 hb' => ?_, fun r hr => ?_, fun r r2 b' m b2 m2 h7 hne hx hb' hb2 hro2 => ?_,
    fun q hq => absurd hq (by rw [hB]; exact List.not_mem_nil), fun q hq => ?_, ?_⟩
  · rw [hB] at hb'
    obtain rfl : r = 7 := by have := hlen hb'; omega
    rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact .inl ⟨List.mem_singleton_self _, fun i hi => by
      obtain ⟨h1, h2, h3⟩ := input_byte h (hin i hi)
      exact ⟨h1, h2, h3⟩⟩
  · rw [List.mem_singleton] at hr
    subst hr
    refine ⟨le_refl _, by rw [hB]; exact List.not_mem_nil, fun b' m hb' => ?_⟩
    rw [hB, hreg7, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨fun i hi => hs2.2.1.getRt (input_byte h (hin i hi)).2.1 (input_byte h (hin i hi)).1, hnw,
      fun i hi => input_not_out h (hin i hi)⟩
  · rw [hB] at hb' hb2 hro2
    have hr := hlen hb'
    have hr2 := hlen hb2
    obtain rfl : r = 7 := by omega
    rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hro7 : 7 ∈ (c1094 s).ro := by show 7 ∈ roF ++ [7]; decide
    have hro2' : r2 ∉ (c1094 s).ro := hro2.resolve_left fun hc => hc hro7
    exact in_low h hS hA rfl rfl rfl hlo (by show ∀ r ∈ [2, 3, 4, 5, 6], r ∈ roF ++ [7]; decide) (by decide) hnw hin
      (by omega) hb2 hro2'
  · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨o, ho, rfl⟩ := hq
    exact alignFact_ok h hS h0B (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
  · have hn35 : (g' 35).toNat = n := by rw [e35, hnn]
    have hSQk : SQ a L' g' := hSQ'.keep hk hlo
    refine ⟨⟨?_, WV.call h hS hA hreg' hs1.2.2.1 hok hmiss hl hfo hSQ'.wts
      (fun j hj => hk _ (keepA_sub _ (keepA_wv _ hj))) hkeep hwv⟩,
      LimbsAt.of3 hβ (hv 1142 (.var 1142) (by simp [w1065vs1]) (by decide))
        (hv 1143 (.var 1143) (by simp [w1065vs1]) (by decide)) (hv 1144 (.var 1144) (by simp [w1065vs1]) (by decide))⟩
    refine ⟨hSQk.app _, ⟨by rw [e32]; exact hb', by rw [e1004, h1412', hk _ hkm.1, e32],
      by rw [hv 33 (.var 34) (by simp [w1065vs1]) (by decide), hk _ hkm.2.2.2.1]; exact h34',
      by rw [hv 1013 (.var 1013) (by simp [w1065vs1]) (by decide), hk _ hkm.2.2.1]; exact h1013',
      by rw [hv 1020 (.var 32) (by simp [w1065vs1]) (by decide)]; exact h32',
      by rw [hv 1029 (.var 1029) (by simp [w1065vs1]) (by decide), hk _ hkm.1]; exact h1029'⟩,
      by rw [e1412, e1004], by rw [hn35, e32], by omega, by omega, ?_, ?_,
      LimbsAt.of3 hβ (hv 1260 (.var 1142) (by simp [w1065vs1]) (by decide))
        (hv 1261 (.var 1143) (by simp [w1065vs1]) (by decide)) (hv 1262 (.var 1144) (by simp [w1065vs1]) (by decide))⟩
    · rw [hv 34 (mul48 (.load 8 16 8)) (by simp [w1065vs1]) (by decide), hn35]
      apply BitVec.eq_of_toNat_eq
      show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 8 16 8) (BitVec.ofNat 64 4))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.load 8 16 8) (BitVec.ofNat 64 4)) (BitVec.ofNat 64
          2))).toNat = _
      rw [hn, mul48_toNat _ (by rw [hnn]; exact h2), hnn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
          (by unfold r9max at h2; omega)]
    · rw [hn35]
      simp only [g', CallB.ghosts, call1065, gC_rax]
      unfold got
      split
      · exact .inl ‹_›
      · exact .inr ⟨L', rfl, hSQk⟩


omit [Host] in
theorem walk1065 : ∀ s < 3, ∃ l1 l2 l3 l4 l5 l6,
    run code jumpTargets cutsC (c1065 s).i (c1065 s).S = some [l1, l2, l3, l4, l5, l6] ∧
    walkB (c1065 s) [.stop, .stop, .stop, .stop, .edge (c1138 s) 8, .callTo (call1065 s)] [l1, l2, l3, l4, l5, l6] =
        true ∧
    leavesOk (w1065chk s) [l1, l2, l3, l4, l5, l6] = true
  | 0, _ => by
    have h1 := w1065_0_ok; have h2 := w1065_chk0; rw [w1065_0] at h1 h2; exact ⟨_, _, _, _, _, _, w1065_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1065_1_ok; have h2 := w1065_chk1; rw [w1065_1] at h1 h2; exact ⟨_, _, _, _, _, _, w1065_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1065_2_ok; have h2 := w1065_chk2; rw [w1065_2] at h1 h2; exact ⟨_, _, _, _, _, _, w1065_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

/-- **The offsets' bounds check passes at the block's head**: the block's index (RBP, ghost 31) is below layout
`s`'s offsets' count (ghost `1164 + 4 s`), the side's blocks' count. -/
theorem inOffs_false {s : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
      (BaseE rt S σ0 m0 a [8] (c1065 s) (Q1065 a s)) g st (rtRel σ0.own)) {d : MachineData} :
    (inOffs s 31).eval ((c1065 s).envAt k g d) = false := by
  obtain ⟨-, -, σ, L, -, -, hq⟩ := hA.p
  obtain ⟨hSQ, -, -, -, hb, -⟩ := hq
  have hne : sideBs a s ≠ [] := List.ne_nil_of_length_pos (show 0 < len a s by omega)
  have hn := (hSQ.1.1.2 s hs hne).2
  simp only [inOffs, SBool.eval, Sym.eval, cmp_ult, Bool.not_eq_false', decide_eq_true_eq]
  show (g 31).toNat < (g (1164 + 4 * s)).toNat
  rw [hn]
  exact hb

/-- **`48 n` within `isize::MAX` at the block's head** (no stop 1697): the block's coordinates' count `n` at most
`r9max` (R9, ghost 32). -/
theorem big48_false (h : BalanceInputs rt S σ0 a m0) {s : Nat} (hs : s < 3)
    (hcnt : ∀ b ∈ sideBs a s, b.coords.length ≤ r9max) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
      (BaseE rt S σ0 m0 a [8] (c1065 s) (Q1065 a s)) g st (rtRel σ0.own)) :
    big48.eval ((c1065 s).envAt k g st.data) = false := by
  set env := (c1065 s).envAt k g st.data
  obtain ⟨-, -, σ, L, hst, -, hq⟩ := hA.p
  obtain ⟨hSQ, h32, -, -, hb, h1412, -⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have hb8 : env.base 8 = g 1412 :=
    Env.base_eq (show ((c1065 s).regions g)[8]? = some (g 1412, 40) by rw [Cut.regions_get]; rfl)
  obtain ⟨hn, hn64⟩ := ncoords (r := 8) (h.stable env.mem0 hst.2.2.2) hs hb (by rw [hb8, h1412, hp])
  have hle := hcnt _ (show blkOf a s (g 31).toNat ∈ sideBs a s by
    unfold blkOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    exact List.getElem_mem hb)
  simp only [big48, SBool.eval, Sym.eval, cmp_eq, cmp_ult]
  change (!decide ((env.load 8 16 8).toNat < (g 32).toNat) && !(env.load 8 16 8 == g 32)) = false
  rw [hn, h32]
  have hnn : (BitVec.ofNat 64 (blkOf a s (g 31).toNat).coords.length).toNat = (blkOf a s (g 31).toNat).coords.length
      := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hr : (BitVec.ofNat 64 r9max).toNat = r9max := by unfold r9max; rfl
  rw [hnn, hr]
  rcases Nat.lt_or_ge (blkOf a s (g 31).toNat).coords.length r9max with hl | hl
  · simp only [hl, decide_true, Bool.not_true, Bool.false_and]
  · have he : BitVec.ofNat 64 (blkOf a s (g 31).toNat).coords.length = BitVec.ofNat 64 r9max := by
      rw [show (blkOf a s (g 31).toNat).coords.length = r9max by omega]
    simp only [he, beq_self_eq_true, Bool.not_true, Bool.and_false]

/-- **The block's head**: a panic, its push (no coordinates) or the terms' block. The offsets' bounds checks (1679,
1559) and the terms' size check (1697, given the side's coordinates' counts at most `r9max`) are refuted; the leaves'
sizes check (1309) is a stop. -/
theorem step_c1065 (hp : Placed code k) (hmal : MallocSpec rt Sr) (h : BalanceInputs rt S σ0 a m0)
    (hSr : Sr + fsz ≤ S) {s : Nat} (hs : s < 3) (hcnt : ∀ b ∈ sideBs a s, b.coords.length ≤ r9max)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
      (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a s (Q1065 a s))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
        (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a s (Q1138 a s))) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1094 s)
        (BaseE rt S σ0 m0 a [7] (c1094 s) (WQB a s (Q1094 a s))) g' st' (rtRel σ0.own)) st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨l1, l2, l3, l4, l5, l6, hrun, hw, hc⟩ := walk1065 s hs
  simp only [walkB, leavesOk, w1065chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hw hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
  obtain ⟨k1, ⟨-, k3⟩, ⟨k4, -⟩, ⟨⟨⟨m5, -⟩, g5⟩, f5⟩, ⟨⟨⟨⟨⟨⟨m6, -⟩, c6⟩, c6'⟩, g6⟩, st6⟩, f6⟩⟩ := hc
  have h0 : (c1065 s).rs[0]? = some (17, fsz + 72) := by rw [show (c1065 s).rs = rsF ++ _ from rfl, rsF_eq]; rfl
  have hA0 := (At2.unwq (At2.unwqb hA).1).1
  have hoff := inOffs_false (d := st.data) hs hA0
  exact At2.walk hp hA hrun ⟨ret_stop h1 _ _, ret_stop h2 _ _, ret_stop h3 _ _, ret_stop h4 _ _, ret_edge h5 _ _,
      ret_call h6 rfl _ _, trivial⟩
    ⟨fun st' hl => absurd ((cond_of hl.2.1 k1).symm.trans hoff) (by decide),
     fun st' hl => (stop_ok hp hA h0 h2 hl).mono fun _ h => .inl h,
     fun st' hl => absurd ((cond_of hl.2.1 k3).symm.trans (big48_false h hs hcnt hA0)) (by decide),
     fun st' hl => absurd ((cond_of hl.2.1 k4).symm.trans hoff) (by decide),
     fun st' hl => .done _ (.inr (.inl ⟨_, At2.wqbF h hS hA (fun hA0 => e1065_1138 h hS hs hA0 h5 m5 g5 hl)
       (fun _ _ _ _ hq => hq.1.wts) h5 m5 hl f5
       (wv_keep g5 fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))
       (beta_keep g5 (by simp [w1065vs0]) (by simp [w1065vs0]) (by simp [w1065vs0]))⟩)),
     fun st1 hl => (e1065_1094 h hSr hmal hs hA h6 m6 f6 c6 c6' g6 hl st6).mono fun _ h => .inr (.inr h), trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
