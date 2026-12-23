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

/-- **At `BIN.lb`**, the combiner drawn, the sponge `sp` after the bytes `bytes`: `PR` with
`afterLambda` left and the `ProverState` holding `sp`, `BinG`, `D` odd. -/
def PLb [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (sp : Sponge) (bytes : List UInt8)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a (afterLambda a) sp bytes sp g d ∧ BinG a g ∧ a.D % 2 = 1

/-- The edge into `BIN.lb`: the layer below's `Vec` headers, `ptr_t + 24 layer - 24`. -/
abbrev σLb : List (Nat × Sym) :=
  [(129, .bin .add .W64 (BIN.below 0) (.lit 18446744073709551600)),
    (130, .bin .add .W64 (BIN.below 1) (.lit 18446744073709551600)),
    (131, .bin .add .W64 (BIN.below 2) (.lit 18446744073709551600))]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
theorem σLb_keep [Kraken.Labels] {env : Env} {j : Nat} (h : j < 129 ∨ 131 < j) : gOf σLb env j = env.vars j := by
  have e : σLb.lookup j = none := by
    simp only [List.lookup]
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
/-- The layer below's `Vec` header of tree `t`: `ptr_t + 24 (layer - 1)`. -/
theorem σLb_eval [Kraken.Labels] {env : Env} (t : Fin 3) (h154 : env.vars 154 + 8#64 = env.vars 152 * 24#64)
    (hD : (env.vars 152).toNat < 64) (h0 : 0 < (env.vars 152).toNat) :
    gOf σLb env (129 + t.val) = off (env.vars (121 + 3 * t.val)) (24 * ((env.vars 152).toNat - 1)) := by
  have e : gOf σLb env (129 + t.val) =
      env.vars (121 + 3 * t.val) + env.vars 154 + 18446744073709551600#64 := by
    fin_cases t <;> rfl
  have hy := r12_toNat h154 hD h0
  rw [e, off, BitVec.add_assoc]
  refine congrArg (_ + ·) ?_
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hy,
    show 24 * (env.vars 152).toNat - 8 + 18446744073709551600 % 2 ^ 64 =
      24 * ((env.vars 152).toNat - 1) + 2 ^ 64 by omega, Nat.add_mod_right]

/-- **A leaf at `BIN.lb`** from a standard cut `A` (the `ProverState` its own region 0, no region
past it), its writes the stack and the sponge (`lnLim`), the `ProverState` holding `h1` there, with
`afterLambda` left at the sponge `h1`: `PLb`; the layer below's `Vec` headers (own regions 1 to 3,
born, read-only) at `ptr_t + 24 (D - 1)`, in the layers' blocks. -/
theorem to_lb (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) (hA0 : A.rs[own 0]? = some (3, 288)) (hAl : A.rs.length = 26)
    (hAd : A.dirty.tail = [(24, 0, 1)]) (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1)) (hAb : A.born = [8, 9])
    {kr : Script (List E × List E)} {sp h1 : Sponge} {bytes : List UInt8} {h : Sponge}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes h g d X) g st)
    (hrest : Rest a (afterLambda a) h1 bytes) (hbg : BinG a g) (hodd : a.D % 2 = 1)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + BIN.lb.i))
    (hok : edgeOk2 σLb A BIN.lb 26 Sy lims = true) (hw : writesWithin Sy lnLim = true)
    (hfs1 : TranscriptTier.FsAt st'.data.dmem (reg m0 .rdx) h1) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.lb
      (fun g d => Base m0 g d ∧ PLb rt S σ0 m0 T pool wp cell dtpoff sc a h1 bytes g d)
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
  have hpr0 : PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes h g st.data := hpr.withX fun _ => trivial
  have hpr' := PR.frame hpre hpr0 hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj | rfl
        · decide
        · decide
        · fin_cases t <;> decide
        · omega
        · decide))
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
      by rw [σLb_keep (by decide), σLb_keep (by decide)]; exact h154⟩, hodd⟩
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
      have e2 : g' (129 + t.val) = env.vars (121 + 3 * t.val) + env.vars 154 + 18446744073709551600#64 := by
        fin_cases t <;> rfl
      rw [Env.base_eq e, e2, show BitVec.ofInt 64 16 = 16#64 from rfl, BitVec.add_assoc,
        show (18446744073709551600#64 : BitVec 64) + 16#64 = 0#64 from rfl, BitVec.add_zero]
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

end

end

end ProverAsm.Bus.X64.Products.R
