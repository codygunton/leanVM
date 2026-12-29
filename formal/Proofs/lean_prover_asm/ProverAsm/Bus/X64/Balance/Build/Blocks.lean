module

public import ProverAsm.Bus.X64.Balance.Build.LeafVals
public import ProverAsm.Bus.X64.Balance.Build.Sizes
import Elf.X64.Sym.Cfg.RtPost

/-!
# `prove_balance`'s blocks' loop (1065 to 1195): the store and the loop's edges

For each block `b` of side `s` the code builds its terms (1094 to 1123), then pushes its `LeafBlock` onto the
blocks' `Vec`: `grow_one` when full (1138, 1156), the 88 bytes stored at `buf + 88 len` (1159). It then goes on to
block `b + 1` (`c1065 s`), or after the side's last block to the next side's head (`c915 (s + 1)`), or after the
last side's to the levels' cut (`c1195`).

- `TBuf`, `Pend`: the block's terms in their buffer and its constant part, the model's (`termsAt`); `FS`: the
  `LeafBlock`'s fields in the store's ghosts;
- `Q1159`: at the store, `SQ` with room in the `Vec` (its length below its capacity), the block's facts and fields;
- `store_vals`: the store adds the model's `LeafBlock` (`lbOf`) to the blocks so far (`V.push`), and keeps the rest;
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
open ProverAsm.Contract.Bus.Callees (TermAt)
open ProverAsm.Contract.Bus.BalanceCallees (leafBlockGrowOneLabel)
open ProverAsm.Commit.X64 (unm_of_kept)

@[expose] public section

/-- **The block's facts** with its index in ghost `b`: below the side's count, its address (`32(%rsp)`, 1004),
the weights' count in ghost `w`, the weights (1013), `r9max` (1020), past the side's blocks (1029); the
`LeafBlock`s so far those before it. -/
def BF (a : BalanceArgs) (V : BlkV) (s b w : Nat) (g : Nat → BitVec 64) : Prop :=
  (g b).toNat < len a s ∧ g 1004 = g (ptrG s) + BitVec.ofNat 64 (40 * (g b).toNat) ∧ g w = g (1240 + 8 * s) ∧
    g 1013 = g (1239 + 8 * s) ∧ g 1020 = BitVec.ofNat 64 r9max ∧
    g 1029 = g (ptrG s) + BitVec.ofNat 64 (40 * len a s) ∧ V.lbs = lbsUp a s (g b).toNat

/-- **The terms `ts` in the buffer at `tp`** of `cap` entries, a block of `X` unless empty; their count `n`. -/
def TBuf (X : List (BitVec 64 × Nat)) (d : DataMem) (tp : BitVec 64) (cap n : Nat)
    (ts : Array ProverAsm.Model.Bus.Leaves.Term) : Prop :=
  n = ts.size ∧ ts.size ≤ cap ∧ 48 * cap < 2 ^ 63 ∧ tp ≠ 0 ∧ tp.toNat % 8 = 0 ∧ (cap = 0 ∨ (tp, 48 * cap) ∈ X) ∧
    ∀ j (h : j < ts.size), TermAt d (off tp (48 * j)) ts[j]

/-- **The block's terms and constant part done**: side `s`'s block (ghost `b`), its terms' capacity, buffer and length
in ghosts `c`, `p`, `n`, the constant part in ghosts `e` to `e + 2`, the model's. -/
def Pend (a : BalanceArgs) (V : BlkV) (s b c p n e : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  TBuf V.X d (g p) (g c).toNat (g n).toNat (lbOf a s (g b).toNat).terms ∧
    LimbsAt (lbOf a s (g b).toNat).constPart g e

/-- **The `LeafBlock`'s fields before the store** (ghosts `fieldsG`): side `s`'s block (ghost 32). -/
def FS (a : BalanceArgs) (V : BlkV) (s : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Pend a V s 32 36 35 34 1034 g d ∧ (g 31).toNat = (lbOf a s (g 32).toNat).offset ∧
    (g 1014).toNat = (lbOf a s (g 32).toNat).kappa ∧ (g 1015).toNat = (lbOf a s (g 32).toNat).rows

/-- **At the store** (1159): `SQ`, region 7 (1414) the slot `buf + 88 len`, the `Vec`'s length below its capacity,
the block's facts (RBP, ghost 32, the block; R12, 33, the weights' count) and its `LeafBlock`'s fields. -/
def Q1159 (a : BalanceArgs) (V : BlkV) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g d => SQ a V L g ∧ g 1414 = g 1001 + g 1002 * BitVec.ofNat 64 88 ∧ (g 1002).toNat < (g 1081).toNat ∧
    BF a V s 32 33 g ∧ FS a V s g d.dmem

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat} {V : BlkV}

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

/-- One more `LeafBlock`. -/
def BlkV.push (V : BlkV) (lb : ProverAsm.Model.Bus.Leaves.LeafBlock) : BlkV :=
  ⟨V.p, V.lbs ++ [lb], V.X⟩

omit [Host] in
/-- **`SQ` with one more block in the `Vec`**: the length on by one, below the capacity before. -/
theorem SQ.inc {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} (h : SQ a V L g)
    (hlt : (g 1002).toNat < (g 1081).toNat) (hk : ∀ j ∈ keepA ++ [1001, 1081, 1082], g' j = g j)
    (hlo : ∀ j < 31, g' j = g j) (h1 : (g' 1002).toNat = (g 1002).toNat + 1)
    (lb : ProverAsm.Model.Bus.Leaves.LeafBlock) : SQ a (V.push lb) L g' := by
  obtain ⟨hPA, ⟨-, h2, h3⟩, h4, h5, h6, h7⟩ := h
  have hkA : ∀ j ∈ keepA, g' j = g j := fun j hj => hk j (List.mem_append_left _ hj)
  have e : ∀ j ∈ [1001, 1081, 1082], g' j = g j := fun j hj => hk j (List.mem_append_right _ hj)
  refine ⟨hPA.keep (fun x hx => hx) hkA hlo, ?_, ?_, (e 1082 (by simp)).trans h5,
    by rw [h1, h6]; simp [BlkV.push], by rw [e 1081 (by simp), e 1082 (by simp)]; exact h7⟩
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

omit [Host] in
/-- The terms in their buffer, where memory agrees on the bytes of blocks that hold it. -/
theorem TBuf.keep {X : List (BitVec 64 × Nat)} {d d' : DataMem} {tp : BitVec 64} {cap n : Nat}
    {ts : Array ProverAsm.Model.Bus.Leaves.Term} (h : TBuf X d tp cap n ts) (hnw : ∀ x ∈ X, NoWrap x.1 x.2)
    (hk : ∀ q, InBlk X q → d'.get? q = d.get? q) : TBuf X d' tp cap n ts := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun j hj => term_move (h7 j hj) ?_⟩
  have hx := h6.resolve_left (by omega)
  have hin : InL X tp (48 * ts.size) := ⟨_, hx, le_refl _, by dsimp only; omega⟩
  exact (hin.agree (hin.nowrap hnw) hk).sub (by omega)

omit [Host] in
theorem TBuf.mono {X X' : List (BitVec 64 × Nat)} {d : DataMem} {tp : BitVec 64} {cap n : Nat}
    {ts : Array ProverAsm.Model.Bus.Leaves.Term} (h : TBuf X d tp cap n ts) (hX : ∀ x ∈ X, x ∈ X') :
    TBuf X' d tp cap n ts :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.imp_right (hX _), h.2.2.2.2.2.2⟩

omit [Host] in
/-- **The block's terms and constant part** in other ghosts that agree with them, where memory agrees on the terms'
blocks. -/
theorem Pend.keep {s b c p n e b' c' p' n' e' : Nat} {g g' : Nat → BitVec 64} {d d' : DataMem}
    (h : Pend a V s b c p n e g d) (hnw : ∀ x ∈ V.X, NoWrap x.1 x.2)
    (hk : ∀ q, InBlk V.X q → d'.get? q = d.get? q) (hb : g' b' = g b) (hc : g' c' = g c) (hp : g' p' = g p)
    (hn : g' n' = g n) (he : ∀ k < 3, g' (e' + k) = g (e + k)) : Pend a V s b' c' p' n' e' g' d' := by
  unfold Pend
  rw [hb, hc, hp, hn]
  exact ⟨h.1.keep hnw hk, LimbsAt.move h.2 he⟩

omit [Host] in
/-- The fields in ghosts that agree on them. -/
theorem FS.keep {s : Nat} {g g' : Nat → BitVec 64} {d d' : DataMem} (h : FS a V s g d)
    (hnw : ∀ x ∈ V.X, NoWrap x.1 x.2) (hk : ∀ q, InBlk V.X q → d'.get? q = d.get? q)
    (hg : ∀ j ∈ 32 :: fieldsG, g' j = g j) : FS a V s g' d' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.keep hnw hk (hg 32 (by simp)) (hg 36 (by simp [fieldsG])) (hg 35 (by simp [fieldsG]))
    (hg 34 (by simp [fieldsG])) fun k hk => hg _ (by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp [fieldsG]), ?_, ?_, ?_⟩
  · rw [hg 31 (by simp [fieldsG]), hg 32 (by simp)]; exact h2
  · rw [hg 1014 (by simp [fieldsG]), hg 32 (by simp)]; exact h3
  · rw [hg 1015 (by simp [fieldsG]), hg 32 (by simp)]; exact h4

omit [Host] in
theorem mul88_ofNat (x : BitVec 64) : x * BitVec.ofNat 64 88 = BitVec.ofNat 64 (88 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  generalize x.toNat = n
  omega

omit [Host] in
/-- **The `LeafBlock` at the slot** from the store's bytes and the fields. -/
theorem lb_store {s : Nat} {g : Nat → BitVec 64} {d d' : DataMem} {env : Env} (henv : env.vars = g)
    (hs : s < 3) (hF : FS a V s g d) (hnw : ∀ x ∈ V.X, NoWrap x.1 x.2)
    (hk : ∀ q, InBlk V.X q → d'.get? q = d.get? q) {q : BitVec 64}
    (hw : ∀ w ∈ lbW s, ∀ i < w.n, d'.get? (q + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i)) :
    LBAt V.X d' q (lbOf a s (g 32).toNat) := by
  subst henv
  obtain ⟨⟨hT, hC⟩, h31, h14, h15⟩ := hF
  have hu : ∀ {o j : Nat}, (⟨7, o, 8, .var j⟩ : Write) ∈ lbW s → UsizeAt d' (off q o) (env.vars j).toNat :=
    fun {o j} hj => usizeAt_of_bytes (v := env.vars j) fun t ht => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hw _ hj t ht
  have hT' := hT.keep hnw hk
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hT'
  have h0 : ∀ z : BitVec 64, off z 0 = z := fun z => by simp [off]
  refine ⟨env.vars 35, ⟨⟨⟨(env.vars 36).toNat, by simpa only [h0] using hu (o := 0) (j := 36) (by simp [lbW]),
    hu (by simp [lbW]), by rw [← t1]; exact hu (by simp [lbW]), t2, by omega, t4, t5⟩, t7⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun hz => ?_, ?_⟩
  · have := usizeAt_of_bytes (d := d') (a := off q 24) (v := BitVec.ofNat 64 s) fun t ht => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hw ⟨7, 24, 8, .lit s⟩ (by simp [lbW]) t ht
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  · rw [← h31]; exact hu (by simp [lbW])
  · rw [← h14]; exact hu (by simp [lbW])
  · rw [← h15]; exact hu (by simp [lbW])
  · refine bytesAt_of_limbsAt hC fun k hk t ht => ?_
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact hw ⟨7, 56, 8, .var 1034⟩ (by simp [lbW]) t ht
    · exact hw ⟨7, 64, 8, .var 1035⟩ (by simp [lbW]) t ht
    · exact hw ⟨7, 72, 8, .var 1036⟩ (by simp [lbW]) t ht
  · intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    have := hw ⟨7, 80, 1, .lit 0⟩ (by simp [lbW]) 0 (by decide)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact this
  · exact ⟨_, t6.resolve_left (by omega), le_refl _, by dsimp only; omega⟩
  · rcases Nat.eq_zero_or_pos (lbOf a s (env.vars 32).toNat).terms.size with hz | hz
    · rw [hz]
      unfold NoWrap
      omega
    · have := hnw _ (t6.resolve_left (by omega))
      unfold NoWrap at this ⊢
      dsimp only at this
      omega

/-- **The store's values**: the model's `LeafBlock` of the block added to those so far, the weights', the offsets'
and the older `LeafBlock`s' memory kept. -/
theorem store_vals (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) H (c1159 s) P g st (rtRel σ0.own))
    {σ σ' : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)}
    (hreg : RegOk σ0 S m0 (c1159 s) (entryB ++ []) g L) (hB : Blocks σ0 m0 σ d L) (hq : Q1159 a V s σ' L g st.data)
    (hv : WV a V g st.data.dmem) {lf : Leaf} {B : Cut2} {p : Nat} {σo : Option (List (Nat × Sym))}
    {wo : Option (List Write)} (hok : leafOk (c1159 s) (.edge B p σo wo) lf = true) (hon : onlyR 7 lf = true)
    (hwc : wordsChk lf.S false (lbW s) = true) (hl : lf.Holds ((c1159 s).envAt k g st.data) k st')
    (hkw : ∀ j ∈ wvG, g' j = g j) : WV a (V.push (lbOf a s (g 32).toNat)) g' st'.data.dmem := by
  obtain ⟨hSQ, hsl, hlt, -, hF⟩ := hq
  obtain ⟨-, hV, h1001, h82, hlen, hX⟩ := hSQ
  have hx := hV.mem.resolve_left (by omega)
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
  have hnwx := hnwL _ hx
  have hr7 : ((c1159 s).regions g)[7]? = some (g 1414, 88) := by
    rw [Cut.regions_get, show (c1159 s).rs = rsF ++ [(1414, 88)] from rfl, rsF_eq]; rfl
  have esl : g 1414 = off V.p (88 * V.lbs.length) := by rw [hsl, h1001, h82, mul88_ofNat, hlen]
  unfold NoWrap at hnwx
  dsimp only at hnwx
  have esn : (g 1414).toNat = (g 1082).toNat + 88 * (g 1002).toNat := by
    rw [esl, off, ← h82, ← hlen, toNat_add_lt' _ (by omega)]
  have hnw7 : NoWrap (g 1414) 88 := by unfold NoWrap; omega
  have hk7 : ∀ {b n}, InL L b n → Apart (g 1414) 88 b n → Agree st.data.dmem st'.data.dmem b n := fun hin hap =>
    leaf_keep7 h hS hA hreg hB hl.1 (leafOk_edge_within hok)
      (limOkE_of (leafOk_edge_low hok).1 (List.all_eq_true.mpr fun _ _ => rfl)) hr7 rfl hnw7 hon hin hap
  -- a block other than the buffer
  have hkb : ∀ y ∈ L, Apart (g 1082) (88 * (g 1081).toNat) y.1 y.2 → Agree st.data.dmem st'.data.dmem y.1 y.2 :=
    fun y hy hap => hk7 ⟨y, hy, le_refl _, le_refl _⟩ (apart_sub hap (by omega) (by omega))
  obtain ⟨L1, L2, hL, hP⟩ := hV.2.2.resolve_left (by omega)
  have hap2 : ∀ y ∈ L2, Apart (g 1082) (88 * (g 1081).toNat) y.1 y.2 := fun y hy => by
    have hpw := hB.1
    rw [hL] at hpw
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 y hy
  have hL2 : ∀ y ∈ L2, y ∈ L := fun y hy => by rw [hL]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
  have hW2 := hP.wl
  have hkX : ∀ q, InBlk V.X q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    obtain ⟨y, hy, h1, h2⟩ := hq
    obtain ⟨hyL, hyn⟩ := hX y hy
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    exact hkb y hyL (pw_apart hB.1 hx hyL hyn.symm) i hi
  have hk2 : ∀ q, InBlk L2 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    obtain ⟨y, hy, h1, h2⟩ := hq
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    exact hkb y (hL2 y hy) (hap2 y hy) i hi
  have hnw2 : ∀ x ∈ L2, NoWrap x.1 x.2 := fun x hx => hnwL x (hL2 x hx)
  refine ⟨fun t ht => ?_, hv.2.1.keepL hnw2 hW2.2.1 (fun l hl => hkw _ (wvG_mem hl (by simp))) hk2, fun j hj => ?_⟩
  · obtain ⟨hw, hb⟩ := hv.1 t ht
    refine ⟨?_, LimbsAt.move hb fun k hk => hkw _ (wvG_mem ht (by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega))⟩
    rw [hkw _ (wvG_mem ht List.mem_cons_self)]
    exact hw.keep (hkb _ (hL2 _ (hW2.1 t ht)) (hap2 _ (hW2.1 t ht)))
  · have hj' : j < V.lbs.length + 1 := by simpa [BlkV.push] using hj
    rcases Nat.lt_or_ge j V.lbs.length with h1 | h1
    · have e : (V.push (lbOf a s (g 32).toNat)).lbs[j] = V.lbs[j] := List.getElem_append_left h1
      rw [e]
      have ea : (off V.p (88 * j)).toNat = (g 1082).toNat + 88 * j := by
        rw [off, ← h82, toNat_add_lt' _ (by omega)]
      refine (hv.2.2 j h1).keep (hk7 ⟨_, hx, by rw [ea]; dsimp only; omega, by rw [ea]; dsimp only; omega⟩ ?_) hkX
      unfold Apart
      omega
    · obtain rfl : j = V.lbs.length := by omega
      have e : (V.push (lbOf a s (g 32).toNat)).lbs[V.lbs.length] = lbOf a s (g 32).toNat := by simp [BlkV.push]
      rw [e]
      show LBAt V.X st'.data.dmem (off V.p (88 * V.lbs.length)) _
      rw [← esl]
      refine lb_store (env := (c1159 s).envAt k g st.data) rfl hs hF (fun x hx => hnwL x (hX x hx).1) hkX
        fun w hw => ?_
      have hw7 : w.r = 7 ∧ w.off + w.n ≤ 88 := by
        simp only [lbW, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩
      exact word_after hl.1 hwc hw (by rw [hw7.1]; exact hr7) hw7.2 (by intro hf; cases hf)

/-- **The store to the next block's head**. -/
theorem e1159_1065 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
      (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1159 s) (.edge (c1065 s) 7 σo wo) lf = true) (hc1 : condIn end40 true lf = true)
    (hg : hasG (c1159 s) (c1065 s) [] (w1159vs0 s) lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1159 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s) (BaseE rt S σ0 m0 a [8] (c1065 s)
        (Q1065 a (V.push (lbOf a s (g 32).toNat)) s))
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
  obtain ⟨hSQ, -, hlt, ⟨hb, h1004, h33, h1013, h1020, h1029, hlb⟩, -⟩ := hq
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
  refine ⟨hSQ.inc hlt hk hlow e1002 _, ?_, ?_, ?_, by omega, e1412, ?_, ?_,
    by rw [e31, lbsUp_succ, ← hlb]; rfl⟩
  · rw [hv 32 (.var 1020) (by simp [w1159vs0])]; exact h1020
  · rw [hv 34 (.var 33) (by simp [w1159vs0]), hk _ hkm.2.2.1]; exact h33
  · rw [hv 1013 (.var 1013) (by simp [w1159vs0]), hk _ hkm.2.1]; exact h1013
  · rw [e1411, mul8_ofNat]
  · rw [hv 1029 (.var 1029) (by simp [w1159vs0]), hk _ hkm.1]; exact h1029

/-- **The store past a side's last block to the next side's head.** -/
theorem e1159_915 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
      (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1159 s) (.edge (c915 (s + 1)) 7 σo wo) lf = true)
    (hg : hasG (c1159 s) (c915 (s + 1)) [] w1159vs1 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1159 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c915 (s + 1))
      (BaseE rt S σ0 m0 a [] (c915 (s + 1)) (Q915 a (V.push (lbOf a s (g 32).toNat)) (s + 1)))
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
  obtain ⟨hSQ, -, hlt, ⟨-, -, -, -, h1020, -⟩, -⟩ := hq
  have e1002 : (g' 1002).toNat = (g 1002).toNat + 1 := by
    rw [hv 1002 len1 (by simp [w1159vs1])]
    exact len1_toNat hlt hSQ.2.1.2.1
  refine ⟨hSQ.inc hlt hk hlow e1002 _, ?_, .inr (by omega), ?_⟩
  · rw [hv 1083 len1 (by simp [w1159vs1]), hv 1002 len1 (by simp [w1159vs1])]
  · rw [hv 32 (.var 1020) (by simp [w1159vs1])]; exact h1020

/-- **The side's last block**: `40` past its address is the end of the side's blocks. -/
theorem last_block (h : BalanceInputs rt S σ0 a m0) {s : Nat} (hs : s < 3) {A : Cut2} {XA : List Nat}
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own))
    {L : List (BitVec 64 × Nat)} (hPA : PA a L g) (hb : (g 32).toNat < len a s)
    (h1004 : g 1004 = g (ptrG s) + BitVec.ofNat 64 (40 * (g 32).toNat))
    (h1029 : g 1029 = g (ptrG s) + BitVec.ofNat 64 (40 * len a s)) {k' : Nat} {A' : Cut2} {d : MachineData}
    (hc : end40.eval (A'.envAt k' g d) = false) : (g 32).toNat + 1 = len a s := by
  simp only [end40, SBool.eval, Sym.eval, cmp_eq, add_eq, Bool.not_eq_false', beq_iff_eq] at hc
  change BitVec.ofNat 64 40 + g 1004 = g 1029 at hc
  have hlen := len_lt h s
  obtain ⟨hnw, -⟩ := side_range h hs (o := 40 * (g 32).toNat) (n := 40) (by decide) (by omega)
  obtain ⟨hnw2, -⟩ := side_range h hs (o := 0) (n := 40 * len a s) (by omega) (by omega)
  obtain ⟨hp, -⟩ := side915 h hs hA hPA
  rw [BitVec.add_zero] at hnw2
  unfold NoWrap at hnw2
  rw [h1004, h1029, BitVec.add_comm, add_lit_add] at hc
  have := congrArg BitVec.toNat hc
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

/-- **The store past the last side's last block to the levels' cut**: the `LeafBlock`s for
part B (`blkM`). -/
theorem e1159_1195 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    (hbd : ∀ V' : BlkV, V'.lbs = lbsUp a 3 0 → LbsOk V'.lbs) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 2)
      (BaseE rt S σ0 m0 a [] (c1159 2) (WQ a V (Q1159 a V 2))) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1159 2) (.edge c1195 7 σo wo) lf = true)
    (hg : hasG (c1159 2) c1195 [] w1159vs2 lf = true) (hon : onlyR 7 lf = true)
    (hc1 : condIn end40 false lf = true) (hwc : wordsChk lf.S false (lbW 2) = true) {st' : MachineState}
    (hl : lf.Holds ((c1159 2).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1195 (BaseB rt S σ0 m0 a c1195 (QL (blkM (lbsUp a 3 0)) none))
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
    (List.all_eq_true.mpr fun _ _ => rfl) hl fun σ L hs' hreg hq => ⟨fun r b n h7 hb => (no_new hl7 h7 hb).elim,
      fun r hr => absurd hr List.not_mem_nil, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hl7 h7 hb).elim,
      fun _ hq => absurd (show _ ∈ ([] : List (Sym × Nat × Int)) from hq) List.not_mem_nil, fun q hq => (by cases hq),
        ?_⟩)
  obtain ⟨hq, hwv⟩ := hq
  have hv' := store_vals (g' := g) h hS (by decide) hA hreg hs'.2.2.1 hq hwv hok hon hwc hl fun _ _ => rfl
  obtain ⟨hSQ, -, hlt, ⟨hb, h1004, -, -, -, h1029, hlb⟩, -⟩ := hq
  have hb1 := last_block h (s := 2) (by decide) hA hSQ.1 hb h1004 h1029 (cond_of hl.2.1 hc1)
  have e1002 : (gOf (sigmaOf (c1159 2) c1195 lf.S) env 1002).toNat = (g 1002).toNat + 1 := by
    rw [hv 1002 len1 (by simp [w1159vs2])]
    exact len1_toNat hlt hSQ.2.1.2.1
  have e1083 : gOf (sigmaOf (c1159 2) c1195 lf.S) env 1083 = gOf (sigmaOf (c1159 2) c1195 lf.S) env 1002 := by
    rw [hv 1083 len1 (by simp [w1159vs2]), hv 1002 len1 (by simp [w1159vs2])]
  have hSQ' := hSQ.inc hlt hk (fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj) e1002 (lbOf a 2 (g 32).toNat)
  have hall : (V.push (lbOf a 2 (g 32).toNat)).lbs = lbsUp a 3 0 := by
    rw [lbsUp_side, show (sideBs a 2).length = (g 32).toNat + 1 from hb1.symm, lbsUp_succ, ← hlb]; rfl
  have hne : (V.push (lbOf a 2 (g 32).toNat)).lbs ≠ [] := by simp [BlkV.push]
  have hM := blkM_of (hbd _ hall) hSQ'.wts (fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1) hv'.2.2 hne
  have hln := hSQ'.2.2.2.2.1
  have e2 : gOf (sigmaOf (c1159 2) c1195 lf.S) env 1002 =
      BitVec.ofNat 64 (V.push (lbOf a 2 (g 32).toNat)).lbs.length := by rw [← hln, ofNat_toNat64]
  rw [hall] at hM
  refine ⟨⟨V.p, _, hM, ?_, hSQ'.2.2.2.1, ?_, ?_⟩, fun j hj => by cases hj⟩
  · rw [List.length_map, ← hall]; exact hSQ'.wts.2.2.1.resolve_left hne
  · rw [List.length_map, ← hall, e1083]; exact e2
  · rw [List.length_map, ← hall]; exact e2

/-! ## The push (1138 to 1159) -/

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

/-- **At the push** (1138): `SQ`, the block's facts (RBP, ghost 31, the block; R12, 32, the weights' count), its terms
and its constant part (`1392` and `2080(%rsp)`), region 8 (1412) the block. -/
def Q1138 (a : BalanceArgs) (V : BlkV) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g d => SQ a V L g ∧ BF a V s 31 32 g ∧ Pend a V s 31 1174 1175 1176 1260 g d.dmem ∧ g 1412 = g 1004 ∧
    g 1411 = g (1163 + 4 * s) + BitVec.ofNat 64 (8 * (g 31).toNat)

/-- **After `grow_one`** (1157): part A's facts and the blocks' `Vec` (`8(%rsp)` not yet its new buffer), its length
below its capacity, the block's facts and its `LeafBlock`'s fields. -/
def Q1157 (a : BalanceArgs) (V : BlkV) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g d => PA a L g ∧ VecI a L g ∧ VG V L g ∧ (g 1002).toNat < (g 1081).toNat ∧ BF a V s 32 33 g ∧
    FS a V s g d.dmem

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
theorem BF.shift {s : Nat} {g g' : Nat → BitVec 64} (h : BF a V s 31 32 g) (h32 : g' 32 = g 31) (h33 : g' 33 = g 32)
    (hk : ∀ j ∈ keepB, g' j = g j) (hp : g' (ptrG s) = g (ptrG s)) (h1240 : g' (1240 + 8 * s) = g (1240 + 8 * s))
    (h1239 : g' (1239 + 8 * s) = g (1239 + 8 * s)) : BF a V s 32 33 g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by rw [h32]; exact h1, by rw [hk 1004 (by decide), hp, h32]; exact h2, by rw [h33, h1240]; exact h3,
    by rw [hk 1013 (by decide), h1239]; exact h4, by rw [hk 1020 (by decide)]; exact h5,
    by rw [hk 1029 (by decide), hp]; exact h6, by rw [h32]; exact h7⟩

/-- **The `LeafBlock`'s fields from the push's leaf** (`fieldsV`): the offset from the layout's (region 7), `kappa` and
rows from the block (region 8), the terms and the constant part from the frame. -/
theorem fields_of (h : BalanceInputs rt S σ0 a m0) {s : Nat} (hs : s < 3) {g g' : Nat → BitVec 64}
    {st : MachineState} {d' : DataMem}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
      (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a V s (Q1138 a V s))) g st (rtRel σ0.own))
    {σ : RtState} {L : List (BitVec 64 × Nat)} (hin : InputsKept a m0 st.data.dmem)
    (hB : ∀ x ∈ L, NoWrap x.1 x.2) (hq : Q1138 a V s σ L g st.data) (hv : WV a V g st.data.dmem)
    (hk : ∀ q, InBlk V.X q → d'.get? q = st.data.dmem.get? q)
    (hg : ∀ q ∈ fieldsV, g' q.1 = q.2.eval ((c1138 s).envAt k g st.data)) (h32 : g' 32 = g 31) : FS a V s g' d' := by
  obtain ⟨hSQ, ⟨hb, h1004, -⟩, hP, h1412, h1411⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have hX : ∀ x ∈ V.X, x ∈ L := fun x hx => (hSQ.2.2.2.2.2 x hx).1
  have hb7 : ((c1138 s).envAt k g st.data).base 7 = g 1411 :=
    Env.base_eq (show ((c1138 s).regions g)[7]? = some (g 1411, 8) by rw [Cut.regions_get]; rfl)
  have hb8 : ((c1138 s).envAt k g st.data).base 8 = g 1412 :=
    Env.base_eq (show ((c1138 s).regions g)[8]? = some (g 1412, 40) by rw [Cut.regions_get]; rfl)
  obtain ⟨-, hkp, hrw⟩ := side_blocks (h.stable st.data.dmem hin) hs (g 31).toNat hb
  rw [← blkOf_getElem hb] at hkp hrw
  have e8 : ((c1138 s).envAt k g st.data).base 8 = off (sideP m0 s) (40 * (g 31).toNat) := by
    rw [hb8, h1412, h1004, hp]
  have hof := (hv.2.1 s hs).2 (g 31).toNat (by rw [offsets_len]; exact hb)
  refine ⟨hP.keep (fun x hx => hB x (hX x hx)) hk h32 (hg (36, _) (by simp [fieldsV]))
    (hg (35, _) (by simp [fieldsV])) (hg (34, _) (by simp [fieldsV])) fun kk hkk => ?_, ?_, ?_, ?_⟩
  · rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl
    · exact hg (1034, .var 1260) (by simp [fieldsV])
    · exact hg (1035, .var 1261) (by simp [fieldsV])
    · exact hg (1036, .var 1262) (by simp [fieldsV])
  · rw [hg (31, .load 7 0 8) (by simp [fieldsV]), h32]
    have hu : UsizeAt ((c1138 s).envAt k g st.data).mem0 (((c1138 s).envAt k g st.data).base 7 + BitVec.ofNat 64 0)
        (lbOf a s (g 31).toNat).offset := by
      rw [hb7, BitVec.add_zero, h1411]
      show UsizeAt st.data.dmem _ ((ProverAsm.Model.Bus.Balance.layout (sideBs a s)).offsets.getD (g 31).toNat 0)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [offsets_len]; exact hb), Option.getD_some]
      exact hof
    show (((c1138 s).envAt k g st.data).load 7 0 8).toNat = _
    rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1]
  · rw [hg (1014, .load 8 24 8) (by simp [fieldsV]), h32]
    show (((c1138 s).envAt k g st.data).load 8 24 8).toNat = _
    rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize (by rw [e8]; exact hkp), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hkp.1]
    rfl
  · rw [hg (1015, .load 8 32 8) (by simp [fieldsV]), h32]
    show (((c1138 s).envAt k g st.data).load 8 32 8).toNat = _
    rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize (by rw [e8]; exact hrw), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrw.1]
    rfl

/-- **The push with room to the store.** -/
theorem e1138_1159 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
      (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a V s (Q1138 a V s))) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1138 s) (.edge (c1159 s) 7 σo wo) lf = true) (hmiss : missesR [8] lf = true)
    (hc1 : condIn fullV true lf = true) (hg : hasG (c1138 s) (c1159 s) [] w1138vs0 lf = true)
    (hfo : frameOnly lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1138 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s) (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a V s))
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
  refine edge_slot h hS hA rfl rfl hok hmiss hl fun σ L hs' hreg hq => ?_
  rw [← hg']
  obtain ⟨⟨hq, hwv⟩, -⟩ := hq
  have hkeep := leaf_keepB h hS hA hreg hs'.2.2.1 hl.1 (leafOk_edge_within hok)
    (limOkE_of (leafOk_edge_low hok).1 hmiss) hfo
  have hin : InputsKept a m0 st.data.dmem := by
    obtain ⟨-, -, -, -, hst, -⟩ := hA.p
    exact hst.2.2.2.1
  have hFS := fields_of (g' := g') h hs hA hin (fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1) hq hwv
    (fun q hq' => hkeep q (inBlk_sub (fun x hx => (hq.1.2.2.2.2.2 x hx).1) hq'))
    (fun q hq => hv q.1 q.2 (by simp only [w1138vs0, List.mem_append]; exact .inl (.inl (.inl hq))))
    (hv 32 (.var 31) (by simp [w1138vs0]))
  obtain ⟨hSQ, hBF, -⟩ := hq
  have hlt : (g 1002).toNat < (g 1081).toNat := by
    have := hSQ.2.1.1
    rcases Nat.lt_or_eq_of_le this with h1 | h1
    · exact h1
    · exact absurd (BitVec.eq_of_toNat_eq h1) hc
  have hx := hSQ.2.1.mem.resolve_left (by omega)
  have e1414 : g' 1414 = g 1082 + g 1002 * BitVec.ofNat 64 88 := by
    rw [hv 1414 (slot 1001) (by simp [w1138vs0])]
    show g 1001 + g 1002 * BitVec.ofNat 64 88 = _
    rw [hSQ.2.2.1]
  have hsl : g' 1414 = g' 1001 + g' 1002 * BitVec.ofNat 64 88 := by
    rw [e1414, hk 1001 (by simp [keepS]), hk 1002 (by simp [keepS]), hSQ.2.2.1]
  refine ⟨by rw [e1414]; exact slot_in hs'.2.2.1 hx hlt, hsl, hSQ.keep hk hlow, hsl, ?_,
    hBF.shift (hv 32 (.var 31) (by simp [w1138vs0])) (hv 33 (.var 32) (by simp [w1138vs0])) hkB (hk _ hkm.1)
      (hk _ hkm.2.2.2.1) (hk _ hkm.2.2.1), hFS⟩
  rw [hk 1002 (by simp [keepS]), hk 1081 (by simp [keepS])]; exact hlt

/-- **After `grow_one` to the store**: `8(%rsp)` the new buffer. -/
theorem e1157_1159 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1157 s)
      (BaseE rt S σ0 m0 a [] (c1157 s) (Q1157 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1157 s) (.edge (c1159 s) 7 σo wo) lf = true)
    (hg : hasG (c1157 s) (c1159 s) [] w1157vs lf = true) (hfo : frameOnly lf = true)
    {st' : MachineState}
    (hl : lf.Holds ((c1157 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s) (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a V s))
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
    fun σ L hs' hreg hq => ?_
  rw [← hg']
  obtain ⟨hPA, hV, hG, hlt, hBF, hFS⟩ := hq
  have hkeep := leaf_keepB h hS hA hreg hs'.2.2.1 hl.1 (leafOk_edge_within hok)
    (limOkE_of (leafOk_edge_low hok).1 (List.all_eq_true.mpr fun _ _ => rfl)) hfo
  have hFS' : FS a V s g' st'.data.dmem := hFS.keep (fun x hx => (hs'.2.2.1.2 x (hG.2.2 x hx).1).2.1.2.1)
    (fun q hq => hkeep q (inBlk_sub (fun x hx => (hG.2.2 x hx).1) hq)) fun j hj => hv j (.var j) (by
      simp only [fieldsG, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [w1157vs, fieldsG])
  have hx := hV.mem.resolve_left (by omega)
  have e1414 : g' 1414 = g 1082 + g 1002 * BitVec.ofNat 64 88 := hv 1414 (slot 1082) (by simp [w1157vs])
  obtain ⟨-, hc, h3⟩ := hV
  refine ⟨by rw [e1414]; exact slot_in hs'.2.2.1 hx hlt, by rw [e1414, e1001, e 1002 (by simp)],
    ⟨hPA.keep (fun x hx => hx) hkA hlow, ?_, by rw [e1001, e 1082 (by simp)],
      by unfold VG; rw [e 1002 (by simp), e 1081 (by simp), e 1082 (by simp)]; exact hG⟩,
    by rw [e1414, e1001, e 1002 (by simp)],
    by rw [e 1002 (by simp), e 1081 (by simp)]; exact hlt, ?_, hFS'⟩
  · unfold VecI
    rw [e 1002 (by simp), e 1081 (by simp), e 1082 (by simp)]
    exact ⟨hlt.le, hc, h3.imp_right fun ⟨L1, L2, hL, hP⟩ => ⟨L1, L2, hL, hP.keep (fun x hx => hx) hkA hlow⟩⟩
  · obtain ⟨hA1, hA2, -, hA4⟩ := keepA_mem hs
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hBF
    have e32 : g' 32 = g 32 := hv 32 (.var 32) (by simp [w1157vs])
    refine ⟨by rw [e32]; exact h1, by rw [hkB 1004 (by decide), hkA _ hA1, e32]; exact h2,
      by rw [hv 33 (.var 33) (by simp [w1157vs]), hkA _ hA4]; exact h3,
          by rw [hkB 1013 (by decide), hkA _ hA2]; exact h4,
      by rw [hkB 1020 (by decide)]; exact h5, by rw [hkB 1029 (by decide), hkA _ hA1]; exact h6,
      by rw [e32]; exact h7⟩

/-- **`WQB` across an edge whose leaf writes only the frame**, `β`'s ghosts kept (`hβ`). -/
theorem At2.wqbF (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A B : Cut2} {XA XB : List Nat}
    {s : Nat} {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A (WQB a V s Q)) g st (rtRel σ0.own))
    (F : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B Q') g' st' (rtRel σ0.own))
    (hQW : ∀ σ L g d, Q σ L g d → WL a V L g)
    {lf : Leaf} {p : Nat} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk A (.edge B p σo wo) lf = true) (hlimA : (limOf lf.S).all (fun q => !XA.contains q.1) = true)
    (hl : lf.Holds (A.envAt k g st.data) k st') (hfo : (limOf lf.S).all (·.1 == 0) = true)
    (hkw : ∀ j ∈ wvG, g' j = g j) (hβ : LimbsAt (betaOf a s) g 1142 → LimbsAt (betaOf a s) g' 1142) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQB a V s Q')) g' st' (rtRel σ0.own) :=
  At2.wqb (At2.wqF h hS (At2.unwqb hA).1 F hQW hok hlimA hl hfo hkw) (hβ (At2.unwqb hA).2)

/-- **`WQB` with more terms' blocks.** -/
theorem At2.wqbV {B : Cut2} {XB : List Nat} {V' : BlkV} {s : Nat}
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hB : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQB a V s Q)) g st (rtRel σ0.own))
    (hV : ∀ d, LV V d → LV V' d) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B (WQB a V' s Q)) g st (rtRel σ0.own) :=
  At2.wqb (At2.wqV (At2.unwqb hB).1 hV) (At2.unwqb hB).2

/-! ## The walks -/

/-- `grow_one`'s call from `c1138 s`, back at `c1157 s`. -/
def call1138 (s : Nat) : CallB :=
  { B := c1157 s, p := 7, res := [], args := [(.rdi, .ptr 0 656)], clim := [(0, 656, 672)],
    resM := [(0, 656, 1081), (0, 664, 1082)] }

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

/-- **`WQ` across the store**: an edge from `c1159 s` adds the block's `LeafBlock` to those so far. -/
theorem At2.wqS (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3) {B : Cut2} {XB : List Nat}
    {Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
      (BaseE rt S σ0 m0 a [] (c1159 s) (WQ a V (Q1159 a V s))) g st (rtRel σ0.own))
    (F : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s) (BaseE rt S σ0 m0 a [] (c1159 s) (Q1159 a V s)) g st
        (rtRel σ0.own) →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a XB B Q') g' st' (rtRel σ0.own))
    {lf : Leaf} {p : Nat} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1159 s) (.edge B p σo wo) lf = true) (hon : onlyR 7 lf = true)
    (hwc : wordsChk lf.S false (lbW s) = true) (hl : lf.Holds ((c1159 s).envAt k g st.data) k st')
    (hkw : ∀ j ∈ wvG, g' j = g j) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B
      (BaseE rt S σ0 m0 a XB B (WQ a (V.push (lbOf a s (g 32).toNat)) Q')) g' st' (rtRel σ0.own) := by
  obtain ⟨hdf, hargs, σ, L, hst, hreg, hq, hwv⟩ := hA.p
  have hB := F { hA with p := ⟨hdf, hargs, σ, L, hst, hreg, hq⟩ }
  obtain ⟨d1, d2, σ', L', s1, s2, s3⟩ := hB.p
  exact { hB with p := ⟨d1, d2, σ', L', s1, s2, s3,
    store_vals h hS hs hA hreg hst.2.2.1 hq hwv hok hon hwc hl hkw⟩ }

/-! ## The steps -/

/-- **The push**: with room, at the store; full, `grow_one`'s call leaf (`R`). -/
theorem step_c1138 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
      (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a V s (Q1138 a V s))) g st (rtRel σ0.own)) {R : MachineState → Prop}
    (hgrow : ∀ {lf : Leaf}, leafOk (c1138 s) (.callTo (call1138 s)) lf = true → missesR [8] lf = true →
      condIn fullV false lf = true → hasG (c1138 s) (c1157 s) [1081, 1082] w1138vs1 lf = true →
      frameOnly lf = true → lf.stop = .call leafBlockGrowOneLabel 1157 → frameFree 656 16 lf = true →
      ∀ st1, lf.Holds ((c1138 s).envAt k g st.data) k st1 → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) (fun st' => R st' ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
        (BaseE rt S σ0 m0 a [] (c1159 s) (WQB a V s (Q1159 a V s))) g' st' (rtRel σ0.own)) st := by
  obtain ⟨l1, l2, hrun, hw, hc⟩ := walk1138 s hs
  simp only [walkB, leavesOk, w1138chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨⟨⟨⟨m1, c1⟩, g1⟩, f1⟩, ⟨⟨⟨⟨⟨m2, c2⟩, g2⟩, f2⟩, s2⟩, w2⟩⟩ := hc
  exact At2.walk hp hA hrun ⟨ret_edge h1 _ _, ret_call h2 rfl _ _, trivial⟩
    ⟨fun st' hl => .done _ (.inr ⟨_, At2.wqbF h hS hA (fun _ => e1138_1159 h hS hs hA h1 m1 c1 g1 f1 hl)
       (fun _ _ _ _ hq => hq.1.wts) h1 m1 hl f1
       (wv_keep g1 fun j hj => by simp only [w1138vs0, List.mem_append, keepSV_mem _ (keepA_sub _ hj), or_true])
       (beta_keep g1 (by simp [w1138vs0, keepBV, keepB]) (by simp [w1138vs0, keepBV, keepB])
         (by simp [w1138vs0, keepBV, keepB]))⟩),
     fun st1 hl => (hgrow h2 m2 c2 g2 f2 (beq_iff_eq.mp s2) w2 st1 hl).mono fun _ h => .inl h, trivial⟩

/-- **After `grow_one`**: at the store. -/
theorem step_c1157 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1157 s)
      (BaseE rt S σ0 m0 a [] (c1157 s) (WQB a V s (Q1157 a V s))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
        (BaseE rt S σ0 m0 a [] (c1159 s) (WQB a V s (Q1159 a V s))) g' st' (rtRel σ0.own)) st := by
  obtain ⟨l1, hrun, hw, hc⟩ := walk1157 s hs
  simp only [walkB, leavesOk, w1157chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  exact At2.walk hp hA hrun ⟨ret_edge hw _ _, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, At2.wqbF h hS hA (fun hA0 => e1157_1159 h hS hs hA0 hw hc.1 hc.2 hl)
       (fun _ _ _ _ hq => vec_wl hq.1 hq.2.1 hq.2.2.1) hw (List.all_eq_true.mpr fun _ _ => rfl) hl hc.2
       (wv_keep hc.1 fun j hj => by
         have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) (List.mem_append_left [1002, 1081, 1082] hj)
         simp only [w1157vs, List.mem_append, this, or_true])
       (beta_keep hc.1 (by simp [w1157vs, keepBV, keepB]) (by simp [w1157vs, keepBV, keepB])
         (by simp [w1157vs, keepBV, keepB]))⟩, trivial⟩

/-- **The store**: the next block's head, or the last leaf (`R`: the next side's head or the levels' cut). -/
theorem step_c1159 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
      (BaseE rt S σ0 m0 a [] (c1159 s) (WQB a V s (Q1159 a V s))) g st (rtRel σ0.own)) {R : MachineState → Prop}
    (hnext : ∀ {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)},
      leafOk (c1159 s) (.edge (nxt s) 7 σo wo) lf = true → hasG (c1159 s) (nxt s) [] (vsN s) lf = true →
      condIn end40 false lf = true → onlyR 7 lf = true → wordsChk lf.S false (lbW s) = true → ∀ st',
      lf.Holds ((c1159 s).envAt k g st.data) k st' → R st') :
    Eventually (step1 Host.exe) (fun st' => R st' ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
        (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a (V.push (lbOf a s (g 32).toNat)) s
          (Q1065 a (V.push (lbOf a s (g 32).toNat)) s))) g' st' (rtRel σ0.own)) st := by
  obtain ⟨l1, l2, hrun, hw, hc⟩ := walk1159 s hs
  simp only [walkB, leavesOk, w1159chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨⟨⟨⟨c1, g1⟩, o1⟩, w1⟩, ⟨⟨⟨c2, g2⟩, o2⟩, w2⟩⟩ := hc
  obtain ⟨hAw, hβ⟩ := At2.unwqb hA
  exact At2.walk hp hA hrun ⟨ret_edge h1 _ _, ret_edge h2 _ _, trivial⟩
    ⟨fun st' hl => .done _ (.inr ⟨_, At2.wqb (At2.wqS h hS hs hAw (fun hA0 => e1159_1065 h hS hs hA0 h1 c1 g1 hl)
       h1 o1 w1 hl
       (wv_keep g1 fun j hj => List.mem_append_right _ (keepS2V_mem _ (List.mem_append_left _ hj))))
       (beta_keep g1 (by simp [w1159vs0]) (by simp [w1159vs0]) (by simp [w1159vs0]) hβ)⟩),
     fun st' hl => .done _ (.inl (hnext h2 g2 c2 o2 w2 st' hl)), trivial⟩


/-! ## The block's head (1065) -/

/-- **After the terms' `malloc`** (1094): `SQ`; the block's facts (RBP, ghost 32, the block; R12, 33, the weights'
count), region 7 (1412) the block; R15 (35) its coordinates' count `n`, between 1 and `r9max`, R14 (34) `48 n`;
RAX (31) null or the newest block of `L`, `48 n` bytes, aligned, `SQ` on the blocks before it; the constant part at
`2080(%rsp)` (ghosts 1260 to 1262) the side's `β`. -/
def Q1094 (a : BalanceArgs) (V : BlkV) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => SQ a V L g ∧ BF a V s 32 33 g ∧ g 1412 = g 1004 ∧
    (g 35).toNat = (blkOf a s (g 32).toNat).coords.length ∧ 1 ≤ (g 35).toNat ∧ (g 35).toNat ≤ r9max ∧
    g 34 = BitVec.ofNat 64 (48 * (g 35).toNat) ∧
      (g 31 = 0 ∨ ∃ L', L = (g 31, 48 * (g 35).toNat) :: L' ∧ SQ a V L' g ∧ (g 31).toNat % 8 = 0) ∧
      LimbsAt (betaOf a s) g 1260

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
    {g : Nat → BitVec 64} {st : MachineState} (hβ : LimbsAt (betaOf a s) g 1142)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1065 s)
      (BaseE rt S σ0 m0 a [8] (c1065 s) (Q1065 a V s)) g st (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1065 s) (.edge (c1138 s) 8 σo wo) lf = true) (hmiss : missesR [8] lf = true)
    (hc0 : condIn (.cmp .eq .W64 (.bin .and .W64 (.load 8 16 8) (.load 8 16 8)) (.lit 0)) true lf = true)
    (hg : hasG (c1065 s) (c1138 s) [] w1065vs0 lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1065 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s) (BaseE rt S σ0 m0 a [8] (c1138 s) (Q1138 a V s))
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
  obtain ⟨hSQ, h32, h34, h1013, hb, h1412, h1411, h1029, hlb⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have h0 : (blkOf a s (g 31).toNat).coords.length = 0 := by
    obtain ⟨-, -, -, -, hst, -, -⟩ := hA.p
    obtain ⟨hn, hn64⟩ := ncoords (r := 8) (h.stable env.mem0 hst.2.2.2.1) hs hb (by rw [hb8, h1412, hp])
    have hc := cond_of hl.2.1 hc0
    simp only [SBool.eval, Sym.eval, cmp_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.and_self, beq_iff_eq] at hc
    change env.load 8 16 8 = BitVec.ofNat 64 0 at hc
    rw [hn] at hc
    have := congrArg BitVec.toNat hc
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
  have hne : sideBs a s ≠ [] := List.ne_nil_of_length_pos (show 0 < len a s by omega)
  refine ⟨(g 31).toNat, g (1163 + 4 * s), hb, (hSQ.1.1.2 s hs hne).1, by rw [e1411, h1411],
    by rw [e1412, h1412, hp], al1138 (by rw [e1411, h1411, hk _ hkm.2.2.2.2.1, e31, mul8_ofNat]) (by rw [e1004, e1412]),
    hSQ.keep hk hlow, ?_⟩
  refine ⟨⟨by rw [e31]; exact hb, by rw [e1004, h1412, hk _ hkm.1, e31],
    by rw [hv 32 (.var 34) (by simp [w1065vs0]), hk _ hkm.2.2.2.1]; exact h34,
    by rw [hv 1013 (.var 1013) (by simp [w1065vs0]), hk _ hkm.2.2.1]; exact h1013,
    by rw [hv 1020 (.var 32) (by simp [w1065vs0])]; exact h32,
    by rw [hv 1029 (.var 1029) (by simp [w1065vs0]), hk _ hkm.1]; exact h1029, by rw [e31]; exact hlb⟩, ?_,
    by rw [e1412, e1004], by rw [e1411, h1411, hk _ hkm.2.2.2.2.1, e31]⟩
  unfold Pend lbOf
  rw [e31, hv 1174 (.lit 0) (by simp [w1065vs0]), hv 1175 (.lit 8) (by simp [w1065vs0]),
    hv 1176 (.lit 0) (by simp [w1065vs0])]
  simp only [h0, termsAt_zero]
  exact ⟨⟨rfl, Nat.zero_le _, by decide, by simp [Sym.eval], by simp [Sym.eval], .inl rfl,
    fun j hj => absurd hj (Nat.not_lt_zero _)⟩, LimbsAt.of3 hβ (hv 1260 (.var 1142) (by simp [w1065vs0]))
      (hv 1261 (.var 1143) (by simp [w1065vs0])) (hv 1262 (.var 1144) (by simp [w1065vs0]))⟩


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
      (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a V s (Q1065 a V s))) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk (c1065 s) (.callTo (call1065 s)) lf = true) (hmiss : missesR [8] lf = true)
    (hfo : frameOnly lf = true)
    (hc1 : condIn (.cmp .eq .W64 (.bin .and .W64 (.load 8 16 8) (.load 8 16 8)) (.lit 0)) false lf = true)
    (hc2 : condIn (.and (.not (.cmp .ult .W64 (.load 8 16 8) (.var 32))) (.not (.cmp .eq .W64 (.load 8 16 8)
      (.var 32))))
      false lf = true)
    (hg : hasG (c1065 s) (c1094 s) [31] w1065vs1 lf = true)
    {st1 : MachineState} (hl : lf.Holds ((c1065 s).envAt k g st.data) k st1) (hstop : lf.stop = .call "malloc" 1094) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1094 s)
      (BaseE rt S σ0 m0 a [7] (c1094 s) (WQB a V s (Q1094 a V s))) g' st2 (rtRel σ0.own)) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hA, hβ⟩ := At2.unwqb hA'
  set env := (c1065 s).envAt k g st.data
  obtain ⟨-, hargs, σ, L, hst, -, hq, -⟩ := hA.p
  obtain ⟨hSQ, h32, h34, h1013, hb, h1412, h1411, h1029, -⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have hb8 : env.base 8 = g 1412 :=
    Env.base_eq (show ((c1065 s).regions g)[8]? = some (g 1412, 40) by rw [Cut.regions_get]; rfl)
  obtain ⟨hn, hn64⟩ := ncoords (r := 8) (h.stable env.mem0 hst.2.2.2.1) hs hb (by rw [hb8, h1412, hp])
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
    (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)
    (fun σ => hmal σ) (fun _ h1 h2 => ⟨h1, by rw [hrdi]; omega, h2⟩) (n := 48 * n) (by omega) (al := MallocAligned
      (48 * n))
    (fun _ _ hq => by rw [hrdi] at hq; exact hq) ?_).mono fun _ h => ⟨_, h⟩
  intro st2 σ' σ1 L' hs1 hreg' hq' hs2 hkeep hal
  set g' := (call1065 s).ghosts (c1065 s) lf.S env st2.data with hg'
  have hv : ∀ j v, (j, v) ∈ w1065vs1 → j ≠ 31 → g' j = v.eval env :=
    fun j v hj h31 => gC_hasG hg (by simp [call1065, Ne.symm h31]) _ _ hj
  have hlo : ∀ j < 31, g' j = g j := fun j hj => gC_low hlow hex _ _ hj
  have hk : ∀ j ∈ keepS, g' j = g j := fun j hj => hv j (.var j) (List.mem_append_right _ (keepSV_mem j hj))
    (by intro he; subst he; revert hj; decide)
  have hkm := keepS_mem hs
  obtain ⟨⟨hSQ', h32', h34', h1013', hb', h1412', h1411', h1029', hlb'⟩, hwv⟩ := hq'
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
    have hSQk : SQ a V L' g' := hSQ'.keep hk hlo
    refine ⟨⟨?_, WV.call h hS hA hreg' hs1.2.2.1 hok hmiss hl hfo hSQ'.wts
      (fun j hj => hk _ (keepA_sub _ (keepA_wv _ hj))) hkeep hwv⟩,
      LimbsAt.of3 hβ (hv 1142 (.var 1142) (by simp [w1065vs1]) (by decide))
        (hv 1143 (.var 1143) (by simp [w1065vs1]) (by decide)) (hv 1144 (.var 1144) (by simp [w1065vs1]) (by decide))⟩
    refine ⟨hSQk.app _, ⟨by rw [e32]; exact hb', by rw [e1004, h1412', hk _ hkm.1, e32],
      by rw [hv 33 (.var 34) (by simp [w1065vs1]) (by decide), hk _ hkm.2.2.2.1]; exact h34',
      by rw [hv 1013 (.var 1013) (by simp [w1065vs1]) (by decide), hk _ hkm.2.2.1]; exact h1013',
      by rw [hv 1020 (.var 32) (by simp [w1065vs1]) (by decide)]; exact h32',
      by rw [hv 1029 (.var 1029) (by simp [w1065vs1]) (by decide), hk _ hkm.1]; exact h1029',
        by rw [e32]; exact hlb'⟩,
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
      · exact .inr ⟨L', rfl, hSQk, hal ‹_› 3 (by decide) (by omega)⟩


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
      (BaseE rt S σ0 m0 a [8] (c1065 s) (Q1065 a V s)) g st (rtRel σ0.own)) {d : MachineData} :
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
      (BaseE rt S σ0 m0 a [8] (c1065 s) (Q1065 a V s)) g st (rtRel σ0.own)) :
    big48.eval ((c1065 s).envAt k g st.data) = false := by
  set env := (c1065 s).envAt k g st.data
  obtain ⟨-, -, σ, L, hst, -, hq⟩ := hA.p
  obtain ⟨hSQ, h32, -, -, hb, h1412, -⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have hb8 : env.base 8 = g 1412 :=
    Env.base_eq (show ((c1065 s).regions g)[8]? = some (g 1412, 40) by rw [Cut.regions_get]; rfl)
  obtain ⟨hn, hn64⟩ := ncoords (r := 8) (h.stable env.mem0 hst.2.2.2.1) hs hb (by rw [hb8, h1412, hp])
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
      (BaseE rt S σ0 m0 a [8] (c1065 s) (WQB a V s (Q1065 a V s))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
        (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a V s (Q1138 a V s))) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1094 s)
        (BaseE rt S σ0 m0 a [7] (c1094 s) (WQB a V s (Q1094 a V s))) g' st' (rtRel σ0.own)) st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨l1, l2, l3, l4, l5, l6, hrun, hw, hc⟩ := walk1065 s hs
  simp only [walkB, leavesOk, w1065chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hw hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
  obtain ⟨k1, ⟨-, k3⟩, ⟨k4, -⟩, ⟨⟨⟨⟨m5, z5⟩, -⟩, g5⟩, f5⟩, ⟨⟨⟨⟨⟨⟨m6, -⟩, c6⟩, c6'⟩, g6⟩, st6⟩, f6⟩⟩ := hc
  have h0 : (c1065 s).rs[0]? = some (17, fsz + 72) := by rw [show (c1065 s).rs = rsF ++ _ from rfl, rsF_eq]; rfl
  have hA0 := (At2.unwq (At2.unwqb hA).1).1
  have hoff := inOffs_false (d := st.data) hs hA0
  exact At2.walk hp hA hrun ⟨ret_stop h1 _ _, ret_stop h2 _ _, ret_stop h3 _ _, ret_stop h4 _ _, ret_edge h5 _ _,
      ret_call h6 rfl _ _, trivial⟩
    ⟨fun st' hl => absurd ((cond_of hl.2.1 k1).symm.trans hoff) (by decide),
     fun st' hl => (stop_ok hp hA h0 h2 hl).mono fun _ h => .inl h,
     fun st' hl => absurd ((cond_of hl.2.1 k3).symm.trans (big48_false h hs hcnt hA0)) (by decide),
     fun st' hl => absurd ((cond_of hl.2.1 k4).symm.trans hoff) (by decide),
     fun st' hl => .done _ (.inr (.inl ⟨_, At2.wqbF h hS hA
       (fun hA0 => e1065_1138 h hS hs (At2.unwqb hA).2 hA0 h5 m5 z5 g5 hl)
       (fun _ _ _ _ hq => hq.1.wts) h5 m5 hl f5
       (wv_keep g5 fun j hj => List.mem_append_right _ (keepSV_mem _ (keepA_sub _ hj)))
       (beta_keep g5 (by simp [w1065vs0]) (by simp [w1065vs0]) (by simp [w1065vs0]))⟩)),
     fun st1 hl => (e1065_1094 h hSr hmal hs hA h6 m6 f6 c6 c6' g6 hl st6).mono fun _ h => .inr (.inr h), trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
