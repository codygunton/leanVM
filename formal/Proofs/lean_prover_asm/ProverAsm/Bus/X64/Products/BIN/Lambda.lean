module

public import ProverAsm.Bus.X64.Products.BIN.Step

/-!
# `gkr::prove_products_with`: the binary layer's combiner

At `BIN.hd` with the layer odd, the binary layer (`D` levels above the leaves, the point empty) draws
the combiner `λ`: with a challenge grounded, the code takes it (the tag zeroed, `hd → lb`), else it
zeroes the tag and calls `duplex(2816(%rsp), ps)` (`hd → dl`, `dl → lb`). What remains of
`productsA` is `afterLambda`, the sponge the draw's (`sampled`).

- `FsAt.untag`: a state across a write of its tag `0`, the rest kept, is the sponge's with nothing
  grounding;
- `BinG`: the binary layer's ghosts (the layer `D`, the point's capacity `0`, R12 `24 D - 8`);
- `PLb`: at `BIN.lb`, `PR` with `afterLambda` left, `BinG`, `D` odd;
- `to_lb`: a leaf at `BIN.lb`, the layer below's `Vec`s new regions in the layers' blocks.
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverAsm.Statement.Transcript (sampled groundBytes lanesBytes StateBytes)
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexSym duplexStack duplexed)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **A state across a write of its tag `0`**, its other 232 bytes kept: a state of the sponge with
nothing grounding (a grounded challenge's bytes left as the spare ones). -/
theorem FsAt.untag {d d' : DataMem} {p : BitVec 64} {s : Sponge} (h : TranscriptTier.FsAt d p s)
    (h0 : ∀ i < 8, d'.get? (p + BitVec.ofNat 64 i) = some 0)
    (hk : ∀ i, 8 ≤ i → i < 240 → d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    TranscriptTier.FsAt d' p { s with ground := none } := by
  obtain ⟨B, hB, hat⟩ := h
  have hBl := NativeProver.Transcript.length_stateBytes hB
  obtain ⟨hle, spare, hsp, rfl⟩ := hB
  have hw0 : LeanVM.Protocol.KeccakHash.wordBytes (0 : UInt64) = List.replicate 8 0 := by decide
  obtain ⟨w, sp', hw, hsp', hg⟩ : ∃ w : UInt64, ∃ sp' : List UInt8,
      (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 ∧ sp'.length = 24 ∧
      groundBytes s.ground spare = LeanVM.Protocol.KeccakHash.wordBytes w ++ sp' := by
    cases s.ground with
    | some c => exact ⟨1, c.toBytes, by decide, NativeProver.Transcript.length_toBytes c, rfl⟩
    | none => exact ⟨0, spare, by decide, hsp, rfl⟩
  have hB' : StateBytes (groundBytes none sp' ++ lanesBytes (duplexInput s) ++
      LeanVM.Protocol.KeccakHash.wordBytes s.pending.length.toUInt64) { s with ground := none } :=
    ⟨hle, sp', hsp', rfl⟩
  have hBl' := NativeProver.Transcript.length_stateBytes hB'
  refine ⟨_, hB', fun i hi => ?_⟩
  rw [hBl'] at hi
  rw [hg, List.append_assoc, List.append_assoc] at hat hBl
  simp only [NativeProver.Transcript.groundBytes_none, hw0, List.append_assoc]
  by_cases h8 : i < 8
  · rw [h0 i h8, List.getElem_append_left (by simp; omega)]
    interval_cases i <;> rfl
  · have key : ∀ (X X' Y : List UInt8), X.length = 8 → X'.length = 8 → ∀ j (h1 : j < (X ++ Y).length)
        (h2 : j < (X' ++ Y).length), 8 ≤ j → (X ++ Y)[j] = (X' ++ Y)[j] := by
      intro X X' Y hX hX' j h1 h2 hj
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp [hX, hX']
    rw [hk i (by omega) hi, hat i (by rw [hBl]; exact hi)]
    exact congrArg some (key _ _ _ hw (by simp) i _ _ (by omega))

/-- **The binary layer's ghosts**: the layer (ghost 152) `D`, the point's capacity (150) `0`, R12
(154) `24 D - 8`. -/
def BinG (a : ProductsArgs) (g : Nat → BitVec 64) : Prop :=
  (g 152).toNat = a.D ∧ g 150 = 0 ∧ g 154 + 8#64 = g 152 * 24#64

/-- **The layer below's `Vec` headers** (ghosts 129 to 131): `ptr_t + 24 (D - 1)`, `below t` 16 bytes
in. -/
def HdrG (a : ProductsArgs) (g : Nat → BitVec 64) : Prop :=
  ∀ t : Fin 3, g (129 + t.val) + 16#64 = g (121 + 3 * t.val) + g 154 ∧
    g (129 + t.val) = off (g (121 + 3 * t.val)) (24 * (a.D - 1))

/-- **At `BIN.lb`**, the combiner drawn, the sponge `sp` after the bytes `bytes`: `PR` with
`afterLambda` left and the `ProverState` holding `sp`, `BinG`, `D` odd, the layer below's headers. -/
def PLb [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (sp : Sponge) (bytes : List UInt8)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell sc a (afterLambda a) sp bytes sp g d ∧ BinG a g ∧ a.D % 2 = 1 ∧ HdrG a g

/-- The edge into `BIN.lb`. -/
abbrev σLb : List (Nat × Sym) := BIN.σLbS

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
theorem σLb_keep [Kraken.Labels] {env : Env} {j : Nat} (h : j < 129 ∨ 131 < j) : gOf σLb env j = env.vars j := by
  have e : σLb.lookup j = none := by
    simp only [σLb, BIN.σLbS, List.lookup]
    rcases h with h | h <;>
      simp [show (j == 129) = false by simp; omega, show (j == 130) = false by simp; omega,
        show (j == 131) = false by simp; omega]
  simp [gOf, sv, e, Sym.eval]

omit [Host] in
/-- R12 `24 layer - 8`, as a number. -/
theorem r12_toNat {y x : BitVec 64} (h : y + 8#64 = x * 24#64) (hx : x.toNat < 64) (h0 : 0 < x.toNat) :
    y.toNat = 24 * x.toNat - 8 := by
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 8) (by decide), Nat.mod_eq_of_lt (a := 24) (by decide),
    Nat.mod_eq_of_lt (a := x.toNat * 24) (by omega)] at e
  have := y.isLt
  omega

omit [Host] in
/-- `below t`'s value: `ptr_t + 24 layer - 8`. -/
theorem below_eval [Kraken.Labels] (env : Env) (t : Nat) :
    (BIN.below t).eval env = env.vars (121 + 3 * t) + env.vars 154 := by
  simp only [BIN.below, BIN.v, Sym.eval, BinOp.apply, low_W64, ext_W64]

omit [Host] in
/-- The edge's ghost `129 + t`: `below t` less 16. -/
theorem σLb_val [Kraken.Labels] (env : Env) (t : Fin 3) :
    gOf σLb env (129 + t.val) = env.vars (121 + 3 * t.val) + env.vars 154 + 18446744073709551600#64 := by
  have e : sv σLb (129 + t.val) = .bin .add .W64 (BIN.below t.val) (.lit 18446744073709551600) := by
    fin_cases t <;> rfl
  show (sv σLb _).eval env = _
  rw [e]
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, below_eval]

omit [Host] in
/-- The layer below's `Vec` header of tree `t`: `ptr_t + 24 (layer - 1)`. -/
theorem σLb_eval [Kraken.Labels] {env : Env} (t : Fin 3) (h154 : env.vars 154 + 8#64 = env.vars 152 * 24#64)
    (hD : (env.vars 152).toNat < 64) (h0 : 0 < (env.vars 152).toNat) :
    gOf σLb env (129 + t.val) = off (env.vars (121 + 3 * t.val)) (24 * ((env.vars 152).toNat - 1)) := by
  have hy := r12_toNat h154 hD h0
  rw [σLb_val, off, BitVec.add_assoc]
  refine congrArg (_ + ·) ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hy,
    show 24 * (env.vars 152).toNat - 8 + 18446744073709551600 % 2 ^ 64 =
      24 * ((env.vars 152).toNat - 1) + 2 ^ 64 by omega, Nat.add_mod_right]

/-- `PR` with the layers below `L = D` (`PLoop`'s at the binary layer) is `PR` with all of them: the
levels below `D` and the root are every level. -/
theorem PR.ofTop {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8}
    {held : Sponge} {g : Nat → BitVec 64} {d : MachineData} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {L : Nat} (h : PR rt S σ0 m0 T pool wp cell sc a kr sp bytes held g d X (some L)) (hL : L = a.D) :
    PR rt S σ0 m0 T pool wp cell sc a kr sp bytes held g d X :=
  h.relax fun t ls hl => by
    subst hL
    have hb : LayersBelow a.D a.D (a.P t) ls := hl
    exact (⟨hb.1, fun j hj hk => hb.2 j hj (Nat.lt_or_eq_of_le hj) hk⟩ : LayersOf a.D (a.P t) ls)

/-- **A leaf at `BIN.lb`** from a standard cut `A` (the `ProverState` its own region 0, no region
past it), its writes the stack and the sponge (`lnLim`), the `ProverState` holding `h1` there, with
`afterLambda` left at the sponge `h1`: `PLb`; the layer below's `Vec` headers (own regions 1 to 3,
born, read-only) at `ptr_t + 24 (D - 1)`, in the layers' blocks. -/
theorem to_lb (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) (hA0 : A.rs[own 0]? = some (3, 288)) (hAl : A.rs.length = 26)
    (hAd : A.dirty.tail = [(24, 0, 1)]) (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) (hAb : A.born = [8, 9])
    {kr : Script (List E × List E)} {sp h1 : Sponge} {bytes : List UInt8} {h : Sponge}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell sc a kr sp bytes h g d X) g st)
    (hrest : Rest a (afterLambda a) h1 bytes) (hbg : BinG a g) (hodd : a.D % 2 = 1)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + BIN.lb.i))
    (hok : edgeOk2 σLb A BIN.lb 26 Sy lims = true) (hw : writesWithin Sy lnLim = true)
    (hfs1 : TranscriptTier.FsAt st'.data.dmem (reg m0 .rdx) h1) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.lb
      (fun g d => Base m0 g d ∧ PLb rt S σ0 m0 T pool wp cell sc a h1 bytes g d)
      (gOf σLb (A.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpr := hA.p.2
  have hfx := hA.fixed
  have hBs : Std BIN.lb := cut2_std
  let env := A.envAt k g st.data
  let g' := gOf σLb env
  have hg : ∀ j, j < 129 ∨ 131 < j → g' j = g j := fun j h => σLb_keep h
  have hgg : ∀ j, BaseG j → g' j = g j := fun j hj => gOf_base (by decide) hj
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hso := hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR := lnLim_scratch (k := k) hpre hS hAs hA0 hfx hb (d := st.data)
  have hreg0 : env.regions[own 0]? = some (g 3, 288) := regions_some hA0
  obtain ⟨hD152, h150, h154⟩ := hbg
  have hD64 := hpr.D64
  have hD0 : 0 < a.D := by omega
  obtain ⟨σ, -, -, -, -, -, hly, -⟩ := hpr.rt
  /- own region `1 + t`: tree `t`'s layer below's `Vec`, in its layers' block -/
  have hown : ∀ t : Fin 3, g' (129 + t.val) = off (g (121 + 3 * t.val)) (24 * (a.D - 1)) ∧
      NewBlkM σ0 m0 T sc.lines a.taken σ st.data (g' (129 + t.val)) 24 := by
    intro t
    have ev := σLb_eval (env := env) t h154 (by show (g 152).toNat < 64; omega) (by show 0 < (g 152).toNat; omega)
    rw [show (env.vars 152).toNat = a.D from hD152] at ev
    refine ⟨ev, ?_⟩
    obtain ⟨ls, ⟨-, hc, -, hnew, -⟩, hof⟩ := hly t
    rw [hof.1] at hc
    show NewBlkM σ0 m0 T sc.lines a.taken σ st.data (gOf σLb env (129 + t.val)) 24
    rw [ev]
    exact hnew.sub (by omega) (by omega)
  have hb' : Base m0 g' st'.data := Base.next hgg hb (hm.df.trans hb.df)
  have hpr0 : PR rt S σ0 m0 T pool wp cell sc a kr sp bytes h g st.data := hpr.withX fun _ => trivial
  have hpr' := PR.frame hpre hpr0 hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj | ⟨hj1, hj2⟩
        · decide
        · decide
        · fin_cases t <;> decide
        · omega
        · interval_cases j <;> decide))
      hso hk (fun y h => (hR y h).imp_right (sponge_arg hpre)) (psHdr_not hpre hR) hrest
      (fun σ' hp => PsAt.frame hpre hp hso hk hR hfs1)
  have hown0 : ∀ x, InLim env [(own 0, 0, 288)] x → InRegions (a.regions m0) x := by
    intro x ⟨q, hq, b, sz, hrb, h1, h2⟩
    obtain rfl := List.mem_singleton.mp hq
    rw [hreg0] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    rw [h3] at h1 h2
    exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
  refine pstep hpre hS hAs hBs hA hm hpc hok (by decide) (fun q hq => ?_) ?_ ?_ ?_
    ⟨hpr', ⟨by rw [σLb_keep (by decide)]; exact hD152, by rw [σLb_keep (by decide)]; exact h150,
      by rw [σLb_keep (by decide), σLb_keep (by decide)]; exact h154⟩, hodd, fun t => ⟨?_, (hown t).1.trans
        (by rw [σLb_keep (by omega)]; rfl)⟩⟩
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`
    simp only [hAd, lims, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (hAt g) (cut3_task _) (by decide) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr fun x h => .inr (.inr (hown0 x h))
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := A) hrb) (by rw [hAl]; decide)
  · -- the new regions: the layer below's `Vec` headers, in the layers' blocks, born
    intro r hr b n hrb
    have hr29 : r < 29 := (show BIN.lb.rs.length = 29 by decide) ▸ regions_lt hrb
    obtain ⟨t, rfl⟩ : ∃ t : Fin 3, r = 26 + t.val := ⟨⟨r - 26, by omega⟩, by simp; omega⟩
    have e : BIN.lb.rs[26 + t.val]? = some (129 + t.val, 24) := by fin_cases t <;> rfl
    rw [regions_some e] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    obtain ⟨-, hnew⟩ := hown t
    have hy : ∀ i < 24, OutH σ0 m0 T sc a (g' (129 + t.val) + BitVec.ofNat 64 i) := fun i hi => by
      rcases (hnew.2.2 i hi).1 with (h | h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (line_blocks h)))
      · exact .inr (.inr (.inl (taken_freed h)))
    refine fresh_born hpre hS hAs hBs (fun r (hr : r ∈ A.born) => by
      rw [hAb] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      omega) hA hgg hb' (cut3_task _) (by rw [hg taskG (by decide)]; exact hpr.task)
      (by fin_cases t <;> decide) (by decide) (fun i hi => hk _ (hnew.1 i hi)) hnew.2.1 hy
      fun r2 b2 n2 hne h24 hro2 hrb2 => ?_
    have hl2 : r2 < 29 := (show BIN.lb.rs.length = 29 by decide) ▸ regions_lt hrb2
    rcases (show r2 = 25 ∨ 26 ≤ r2 by omega) with rfl | h26
    · -- the `ProverState`
      rw [regions_some (show BIN.lb.rs[own 0]? = some (3, 288) from rfl)] at hrb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
      rw [hg 3 (by decide), h3]
      refine LayoutTables.apart_of_sep (Q := fun y => RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y)
        (by decide) (by decide) (fun i hi => (hnew.2.2 i hi).1.imp_right taken_freed) fun i hi hq => ?_
      rcases hq with hq | hq
      · exact regions_not_rtMem hpre ⟨_, hps, inRange_add_self hi⟩ hq
      · exact (ps_apart hpre).2 i hi hq
    · exfalso
      have hro : ∀ r3, 26 ≤ r3 → r3 < 29 → r3 ∈ BIN.lb.ro := fun r3 h1 h2 => by
        obtain ⟨u, rfl⟩ : ∃ u : Fin 3, r3 = 26 + u.val := ⟨⟨r3 - 26, by omega⟩, by simp; omega⟩
        fin_cases u <;> decide
      rcases hro2 with h | h
      · exact h (hro _ (by omega) (by have := t.isLt; omega))
      · exact h (hro _ h26 hl2)
  · -- the aliases: `ps`, and `below t` 16 bytes into its `Vec`'s header
    intro q hq
    simp only [BIN.lb, BIN.cutB, cut3, cut2, BIN.hdA, psA, List.tail_cons, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    have hal : ∀ t : Fin 3, (BIN.below t.val).eval (BIN.lb.envAt k g' st'.data) =
        (BIN.lb.envAt k g' st'.data).base (own (1 + t.val)) + BitVec.ofInt 64 16 := by
      intro t
      have e : (BIN.lb.envAt k g' st'.data).regions[own (1 + t.val)]? = some (g' (129 + t.val), 24) := by
        show (BIN.lb.regions _)[own (1 + t.val)]? = _
        rw [Cut.regions_get]
        fin_cases t <;> rfl
      rw [Env.base_eq e, show g' (129 + t.val) = _ from σLb_val env t, show BitVec.ofInt 64 16 = 16#64 from rfl,
        BitVec.add_assoc, show (18446744073709551600#64 : BitVec 64) + 16#64 = 0#64 from rfl, BitVec.add_zero,
        below_eval]
      show g' (121 + 3 * t.val) + g' 154 = _
      rw [hg _ (.inl (by omega)), hg 154 (by decide)]
      rfl
    rcases hq with rfl | rfl | rfl | rfl
    · show g' 3 = _
      rw [Env.base_eq (show (BIN.lb.envAt k g' st'.data).regions[own 0]? = _ from
        regions_some (show BIN.lb.rs[own 0]? = some (3, 288) from rfl)),
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact hal 0
    · exact hal 1
    · exact hal 2
  · intro q hq
    exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [BIN.lb, BIN.cutB, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)
  · -- the header 16 bytes before `below t`
    show g' (129 + t.val) + 16#64 = g' (121 + 3 * t.val) + g' 154
    rw [show g' (129 + t.val) = _ from σLb_val env t, BitVec.add_assoc, show (18446744073709551600#64 : BitVec 64) + 16#64 = 0#64 from rfl, BitVec.add_zero,
      hg _ (.inl (by omega)), hg 154 (by decide)]
    rfl

omit [Host] in
/-- `test $1` of the low byte: the parity. -/
theorem parity8 (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (x.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.and_one_is_mod]
  omega

omit [Host] in
/-- The branch on the layer's parity: odd. -/
theorem layer_odd [Kraken.Labels] {env : Env}
    (h : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 152) (.lit 1)) (.lit 0)).not.eval env = true) :
    (env.vars 152).toNat % 2 = 1 := by
  simp only [SBool.eval, Sym.eval, parity8, Bool.not_eq_true', decide_eq_false_iff_not] at h
  omega

omit [Host] in
/-- At the binary layer, `PHd`'s facts: the layer `D`, odd, the point empty, `BinG`. -/
theorem PHd.bin [Kraken.Labels] {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64}
    {d : MachineData} (h : PHd rt S σ0 m0 T pool wp cell sc a s sp bytes g d) (hodd : (g 152).toNat % 2 = 1) :
    (g 152).toNat = a.D ∧ a.D % 2 = 1 ∧ s.point = [] ∧ BinG a g := by
  obtain ⟨⟨-, h0, hD, -, -, hpar, hlen, hcap, -⟩, h154⟩ := h
  have hD' : (g 152).toNat = a.D := hpar.resolve_right (by omega)
  exact ⟨hD', hD' ▸ hodd, List.eq_nil_of_length_eq_zero (by omega), hD', hcap hD', h154⟩

/-- **The binary layer's combiner drawn**: at the binary layer, the run's rest after `λ` is
`afterLambda`, at the sponge the draw left. -/
theorem rest_lambda (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {s : GkrState} {sp : Sponge}
    {bytes : List UInt8} {n : Nat} (hn : n = a.D) (hodd : a.D % 2 = 1) (hs : s.point = [])
    (h : Rest a (fromLayer a n s) sp bytes) : Rest a (afterLambda a) (sampled sp).2 bytes := by
  rw [hn, fromLayer_bin a hodd (fun t => (hpre.2.2.2.2.2.1 t).2.1) hs] at h
  exact h.sample

omit [Host] in
/-- The byte a leaf leaves at `i` of a region: its write's, else the cut's. -/
theorem get_written [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {r : Nat}
    {b : BitVec 64} {n : Nat} (hrb : env.regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    d.dmem.get? (b + BitVec.ofNat 64 i) = memByte env Sy.mem r b i :=
  hm.mem r b n hrb i hi

/-- **A draw's leaves** at a cut `A` (`λ`'s at `BIN.hd`, the challenge's after the last push): the tag
zeroed, the rest of the sponge kept, the sponge with nothing grounding. -/
theorem cut_untag {A : Cut2} (hA0 : A.rs[own 0]? = some (3, 288)) {g : Nat → BitVec 64}
    {st st' : MachineState} {sp : Sponge} (hfx : Fixed m0 48 g)
    (hfs : TranscriptTier.FsAt st.data.dmem (reg m0 .rdx) sp) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : ∀ j < 240, findWrite (own 0) j Sy.mem = if j < 8 then some (.lit 0, j) else none) :
    TranscriptTier.FsAt st'.data.dmem (reg m0 .rdx) { sp with ground := none } := by
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hreg0 : (A.envAt k g st.data).regions[own 0]? = some (g 3, 288) := regions_some hA0
  refine FsAt.untag hfs (fun i hi => ?_) fun i h8 hi => ?_
  · rw [← h3, get_written hm hreg0 (by omega)]
    unfold memByte
    rw [hw i (by omega)]
    simp only [hi, ↓reduceIte]
    simp [Sym.byteOf, Sym.eval]
  · rw [← h3, get_written hm hreg0 (by omega)]
    unfold memByte
    rw [hw i hi]
    simp only [show ¬i < 8 by omega, ↓reduceIte]
    rfl

/-- **`hd → lb`**, a challenge grounded: taken (the tag zeroed), at `BIN.lb` with the binary layer's
combiner drawn. -/
theorem hd_lb (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.hd
      (fun g d => Base m0 g d ∧ PHd rt S σ0 m0 T pool wp cell sc a s sp bytes g d) g st)
    (hm : Match (BIN.hd.envAt k g st.data) BIN.wkHd.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + BIN.lb.i))
    (hodd : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 152) (.lit 1)) (.lit 0)).not.eval (BIN.hd.envAt k g st.data) = true)
    (htag : (SBool.cmp .eq .W64 (.load (own 0) 0 8) (.lit 1)).not.eval (BIN.hd.envAt k g st.data) = false) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.lb
      (fun g d => Base m0 g d ∧ PLb rt S σ0 m0 T pool wp cell sc a (sampled sp).2 bytes g d)
      (gOf σLb (BIN.hd.envAt k g st.data)) st' := by
  have hph := hA.p.2
  obtain ⟨hD', hodd', hs, hbg⟩ := hph.bin (layer_odd hodd)
  have hpr := hph.1.1
  have hfx := hA.fixed
  obtain ⟨σ, -, -, -, -, ⟨pv, ⟨hfs, -⟩, -⟩, -⟩ := hpr.rt
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  /- the tag `1`: a challenge grounded -/
  obtain ⟨c, hc⟩ : ∃ c, sp.ground = some c := by
    cases hg : sp.ground with
    | some c => exact ⟨c, rfl⟩
    | none =>
      exfalso
      have hl := ProverAsm.Transcript.X64Tier.load_tag (env := BIN.hd.envAt k g st.data) (r := own 0)
        (by rw [Env.base_eq (regions_some (show BIN.hd.rs[own 0]? = some (3, 288) from rfl)), h3]; exact hfs) hg
      simp only [SBool.eval, CmpOp.apply, Sym.eval, Bool.not_eq_false', beq_iff_eq] at htag
      rw [show (BIN.hd.envAt k g st.data).load (own 0) 0 8 = 0 from hl] at htag
      exact absurd htag (by decide)
  have hsm := NativeProver.Transcript.sampled_ground (sponge := sp) hc
  have hrest := rest_lambda hpre hD' hodd' hs hpr.rest
  rw [hsm] at hrest ⊢
  exact to_lb hpre hS cut2_std rfl (by decide) rfl cut3_task rfl (hA.mapP fun h => ⟨h.1, PR.ofTop h.2.1.1 hD'⟩)
    hrest hbg hodd'
    hm hpc (by have := BIN.okHdLb; rwa [BIN.srcLb.1] at this) BIN.hdTag.2.2.2.1 (cut_untag rfl hfx hfs hm BIN.hdTag.2.1)

/-- **At `BIN.dl`**, after the combiner's `duplex`: `PR` with the binary layer's rest from `D`, the
`ProverState` holding the sponge `duplexed sp`, nothing grounding `sp`; `BinG`, `D` odd, the point
empty. -/
def PDl [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (s : GkrState) (sp : Sponge)
    (bytes : List UInt8) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell sc a (fromLayer a a.D s) sp bytes (duplexed sp) g d ∧
    (BinG a g ∧ a.D % 2 = 1 ∧ s.point = [] ∧ sp.ground = none)

/-- **`hd → dl`**, nothing grounded: the tag zeroed, the call of `duplex(2816(%rsp), ps)`, back at
`BIN.dl` with the `ProverState`'s sponge `duplexed`. -/
theorem hd_dl (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (hSd : duplexStack + 3200 ≤ S) (hD : DuplexSpec)
    {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.hd
      (fun g d => Base m0 g d ∧ PHd rt S σ0 m0 T pool wp cell sc a s sp bytes g d) g st)
    (hodd : (g 152).toNat % 2 = 1)
    (htag : (SBool.cmp .eq .W64 (.load (own 0) 0 8) (.lit 1)).not.eval (BIN.hd.envAt k g st.data) = true)
    (hm : Match (BIN.hd.envAt k g st.data) BIN.wkHd.S0 st1.data)
    (hpc : Stop.Ok (BIN.hd.envAt k g st.data) k st1 (.call duplexSym BIN.dl.i)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.dl
      (fun g d => Base m0 g d ∧ PDl rt S σ0 m0 T pool wp cell sc a s sp bytes g d)
      (gC [] [] [] (BIN.hd.envAt k g st.data) st2.data) st2) st1 := by
  have hph := hA.p.2
  obtain ⟨hD', hodd', hs, hbg⟩ := hph.bin hodd
  have hpr := hph.1.1
  have hfx := hA.fixed
  obtain ⟨σ, -, -, -, -, ⟨pv, ⟨hfs, -⟩, -⟩, -⟩ := hpr.rt
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  /- the tag not `1`: nothing grounded -/
  have hg : sp.ground = none := by
    cases hg : sp.ground with
    | none => rfl
    | some c =>
      exfalso
      obtain ⟨B, hB, hat⟩ := hfs
      obtain ⟨-, spare, -, rfl⟩ := hB
      rw [hg, NativeProver.Transcript.groundBytes_some] at hat
      have h1 : BytesAt (BIN.hd.envAt k g st.data).mem0 ((BIN.hd.envAt k g st.data).base (own 0) + BitVec.ofNat 64 0)
          (LeanVM.Protocol.KeccakHash.wordBytes 1) := fun i hi => by
        rw [Env.base_eq (regions_some (show BIN.hd.rs[own 0]? = some (3, 288) from rfl)), h3,
          show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        show st.data.dmem.get? _ = _
        rw [hat i (by simp only [List.length_append] at hi ⊢; omega)]
        simp only [List.append_assoc]
        rw [List.getElem_append_left hi]
      have hl := NativeRustcProverX64.Transcript.load_word h1
      simp only [SBool.eval, CmpOp.apply, Sym.eval, Bool.not_eq_true', beq_eq_false_iff_ne] at htag
      exact htag (by rw [show (BIN.hd.envAt k g st.data).load (own 0) 0 8 = _ from hl]; rfl)
  have hfs1 := cut_untag rfl hfx hfs hm BIN.hdTag.1
  have e : ({ sp with ground := none } : Sponge) = sp := by
    obtain ⟨st0, pd, gr⟩ := sp
    cases hg
    rfl
  rw [e] at hfs1
  exact duplex_call (A := BIN.hd) (B := BIN.dl) hpre hS hSd hD cut2_std cut2_std rfl rfl rfl cut3_task rfl rfl
    (by decide) cut3_task (by decide) rfl
    (List.drop_eq_nil_of_le (by simp [BIN.dl, BIN.cutB, cut3, cut2, alignB, constAl, consts_length]))
    (o := 2816) (by decide) rfl (by decide)
    (L := fun g => BinG a g ∧ a.D % 2 = 1 ∧ s.point = [] ∧ sp.ground = none)
    (hA.mapP fun h => ⟨h.1, by rw [← hD']; exact (PR.ofTop h.2.1.1 hD').withX fun _ => trivial, hbg, hodd', hs, hg⟩)
    hm hpc BIN.callHdDl BIN.hdTag.2.2.1
    BIN.hdTag.2.2.2.2.1 BIN.hdTag.2.2.2.2.2.1 BIN.hdTag.2.2.2.2.2.2 hfs1 (fun _ _ _ => rfl) fun _ h _ => h

/-- **`dl → lb`**: after the combiner's `duplex`, at `BIN.lb` with the combiner drawn. -/
theorem dl_lb (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.dl
      (fun g d => Base m0 g d ∧ PDl rt S σ0 m0 T pool wp cell sc a s sp bytes g d) g st)
    (hm : Match (BIN.dl.envAt k g st.data) BIN.wkDl.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + BIN.lb.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.lb
      (fun g d => Base m0 g d ∧ PLb rt S σ0 m0 T pool wp cell sc a (sampled sp).2 bytes g d)
      (gOf σLb (BIN.dl.envAt k g st.data)) st' := by
  obtain ⟨hpr, hbg, hodd, hs, hg⟩ := hA.p.2
  have hR : ∀ x, InLim (BIN.dl.envAt k g st.data) stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS cut2_std hA.fixed hA.p.1 (by decide) h
  obtain ⟨σ, -, -, -, -, hpsAt, -⟩ := hpr.rt
  obtain ⟨pv, ⟨hfs1, -⟩, -⟩ := PsAt.stack hpre hpsAt (hm.sameOutside_within hA.wf BIN.stkDl.1) (hm.kept_ro hA.wf) hR
  have hsm : (sampled sp).2 = duplexed sp := by
    obtain ⟨st0, pd, gr⟩ := sp
    cases hg
    rfl
  have hrest := rest_lambda hpre rfl hodd hs hpr.rest
  rw [hsm] at hrest ⊢
  exact to_lb hpre hS cut2_std rfl (by decide) rfl cut3_task rfl (hA.mapP fun h => ⟨h.1, h.2.1⟩) hrest hbg hodd
    hm hpc (by have := BIN.okDlLb; rwa [BIN.srcLb.2] at this) BIN.stkDl.2 hfs1

end

end

end ProverAsm.Bus.X64.Products.R
