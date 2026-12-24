module

public import ProverAsm.Bus.X64.Products.BIN.Ml
public import ProverAsm.Bus.X64.Products.BIN.Step

/-!
# `gkr::prove_products_with`: the binary layer's new point, back into the loop

At `BIN.ml` (after `malloc(24)`) a null block goes to `handle_alloc_error` (8785, a panic site,
`panic_leaf`); else to `BIN.mk` (`.LBB384_1057`'s fall-through, 1981), the block own region 1, born.
`mk` stores the challenge `y` in the block; the old point is the empty one of capacity `0` (the binary
layer is the first, `BinG`), so the leaf that frees it never runs (`mk_free_never`) and `mk` goes to
`BIN.nx` (1447), the point `vec![y]` in R15, the layer below `D - 1` from `128(%rsp)`. From `nx` the
loop goes on at `BIN.hd` (`PHd` at the layer `D - 1`) or, at the leaves (`D = 1`), to `RET`'s `res`
(`PRes`).

- `NewPt.frame`, `NewPt.pointAt`: the new block across writes missing the proof's header; with `y`
  stored, the point's `Vec` (`PointAt`, capacity `1`);
- `PsAt.newBlk`: the `ProverState` across writes to the stack and to a new block;
- `ml_mk`, `mk_nx`, `mk_free_never`, `nx_hd`, `nx_res`.
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverAsm.Statement.Transcript (sampled)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- The binary layer's walk state after the challenge `y`: the values `binVals a y`, the point `[y]`. -/
abbrev binS (a : ProductsArgs) (y : E) : GkrState := ⟨binVals a y, [y]⟩

/-- **At `BIN.mk`**, the challenge `y`, the sponge `sp`, the bytes `bytes`: `PR` with the walk from
`D - 1` at `binS` left, the block (ghost 181) new (`NewPt`); `BinL`, `y`'s limbs, the values at 2944;
the block nonzero and 8-aligned. -/
def PMk [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (y : E) (sp : Sponge) (bytes : List UInt8)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a (fromLayer a (a.D - 1) (binS a y)) sp bytes sp g d
      (fun σ g d => NewPt S σ0 m0 T sc a (g 181) σ g d) ∧
    BinL a g ∧ XLanes y 178 g ∧ EsAt d.dmem (g 24 + BitVec.ofNat 64 2944) (binVals a y) ∧
    g 181 ≠ 0 ∧ (g 181).toNat % 8 = 0

/-- **At `BIN.nx`**, after the binary layer: `PR` with the walk from `D - 1` at `binS` left and the
point's `Vec` of capacity `1` at ghost 151 holding `[y]`; the layer below (ghost 152) `D - 1`, `D`
odd, R12 (ghost 154) `24 D - 8`; the values at 2944; the point's pointer nonzero and 8-aligned. -/
def PNx [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (y : E) (sp : Sponge) (bytes : List UInt8)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a (fromLayer a (a.D - 1) (binS a y)) sp bytes sp g d
      (fun σ g d => PointAt S σ0 m0 T sc a 1 (g 151) [y] σ g d) ∧
    (g 152).toNat = a.D - 1 ∧ a.D % 2 = 1 ∧ g 154 + 8#64 = (g 152 + 1#64) * 24#64 ∧
    EsAt d.dmem (g 24 + BitVec.ofNat 64 2944) (binVals a y) ∧ g 151 ≠ 0 ∧ (g 151).toNat % 8 = 0

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- `PR` with other own facts, which follow from `X`'s at the runtime's state. -/
theorem PR.mapX [Kraken.Labels] {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {g : Nat → BitVec 64} {d : MachineData} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {L : Option Nat} (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held g d X L)
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d → X σ g d → X' σ g d) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held g d X' L := by
  obtain ⟨σ, h1, h2, h3, h4, h5, h6, hx⟩ := h.rt
  exact ⟨h.base, h.D, h.D64, h.task, h.ones, h.rest, h.proofApart, h.callApart, σ, h1, h2, h3, h4, h5, h6,
    hX σ h1 hx⟩

omit [Host] in
/-- **The new block across writes** missing the proof's header, under ghosts whose blocks of the
call's were blocks of the call's before. -/
theorem NewPt.frame [Kraken.Labels] {p : BitVec 64} {σ : RtState} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : NewPt S σ0 m0 T sc a p σ g d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hhdr : ∀ i < 16, ¬R (reg m0 .rdx + BitVec.ofNat 64 (240 + i)))
    (hcb : ∀ b, CallBlk T sc a g' d' b → CallBlk T sc a g d b) : NewPt S σ0 m0 T sc a p σ g' d' := by
  obtain ⟨hl, hh, hnc, hps⟩ := h
  have hs' : SameOutside d'.dmem d.dmem R := fun q hq => (hs q hq).symm
  exact ⟨hl, ⟨fun i hi => hk _ (hh.1 i hi), hh.2.1, hh.2.2⟩, fun hc => hnc (hcb _ hc), fun hv w0 w8 =>
    hps hv (ProverAsm.Transcript.X64Tier.WordAt.keep w0 hs' fun i hi => by rw [addr_add]; exact hhdr i (by omega))
      (ProverAsm.Transcript.X64Tier.WordAt.keep w8 hs' fun i hi => by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]; exact hhdr _ (by omega))⟩

omit [Host] in
/-- **The new block holding `y`** is the point's `Vec` of capacity `1`. -/
theorem NewPt.pointAt [Kraken.Labels] {p : BitVec 64} {σ : RtState} {g : Nat → BitVec 64} {d : MachineData} {y : E}
    (h : NewPt S σ0 m0 T sc a p σ g d) (hy : EsAt d.dmem p [y]) : PointAt S σ0 m0 T sc a 1 p [y] σ g d := by
  obtain ⟨hl, hh, hnc, hps⟩ := h
  refine ⟨Nat.le_refl _, hy, .inr ?_⟩
  rw [show 24 * (1 : BitVec 64).toNat = 24 from rfl]
  exact ⟨hl, hh, hnc, fun hv w0 w8 hin => hps hv w0 w8 (List.mem_append_left _ (List.mem_append_left _ hin))⟩

/-- **The `ProverState` across writes to the stack and to the new block** `(p, 24)` (`PsAt.frameW`):
the block's bytes are memory a call may change at the entry or in a block it may free, which the
state's 288 bytes and the round constants are not (`psRc_not_heap`); live and none of the state's
blocks, it is apart from them. -/
theorem PsAt.newBlk (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {g : Nat → BitVec 64} {d d' : MachineData} {sp : Sponge} {bytes : List UInt8} {p : BitVec 64}
    (h : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d) (hla : LiveApart σ d.dmem)
    (hp : NewPt S σ0 m0 T sc a p σ g d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ x, R x → scratchRet m0 S x ∨ InRange p 24 x) :
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d' := by
  obtain ⟨hl, hh, -, hnps⟩ := hp
  have hheap : ∀ x, InRange p 24 x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
    exact (handed_heap hh hi).1
  obtain ⟨_, ⟨hfs, -⟩, _⟩ := id h
  have hfs' := ProverAsm.Transcript.X64Tier.FsAt.keep hfs hs fun i hi hr => by
    have hin : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 i) :=
      inRange_add_self (Nat.lt_of_lt_of_le hi (by show 240 ≤ 288; decide))
    rcases hR _ hr with h | h
    · exact regions_not_stack hpre ⟨_, ps_mem, hin⟩ h
    · exact psRc_not_heap hpre (.inl hin) (hheap _ h)
  refine h.frameW hpre hs hk (W := InRange p 24) (fun x hx => (hR x hx).imp_right .inr)
    (fun i hi hx => psRc_not_heap hpre (.inl (inRange_add_self hi)) (hheap _ hx))
    (fun pv hP _ b hb y hy hyp => ?_)
    (fun i hi hx => psRc_not_heap hpre (.inr (inRange_add_self hi)) (hheap _ hx)) hfs'
  obtain ⟨c0, c8, -, -⟩ := hP.2.1.1
  have hbl := psHeap_live hP b hb
  have hne : b ≠ (p, 24) := fun e => hnps pv c0 c8 (e ▸ hb)
  have : Std.Symm fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2 :=
    ⟨fun _ _ h => ProverAsm.Transcript.X64Tier.Apart.symm h⟩
  have hap := hla.2.1.forall hbl hl hne
  exact not_both (hla.2.2 b hbl).2.1 (hla.2.2 _ hl).2.1 hap hy hyp

omit [Host] in
theorem gOf_nil [Kraken.Labels] (env : Env) : gOf [] env = env.vars := by
  funext j
  simp [gOf, sv, Sym.eval]

omit [Host] in
theorem nxσ_keep [Kraken.Labels] {env : Env} {x y : Sym} {j : Nat} (hj : j ≠ 151 ∧ j ≠ 152) :
    gOf [(151, x), (152, y)] env j = env.vars j := by
  have e : ([(151, x), (152, y)] : List (Nat × Sym)).lookup j = none := by
    simp [List.lookup, show (j == 151) = false by simp; omega, show (j == 152) = false by simp; omega]
  simp [gOf, sv, e, Sym.eval]

omit [Host] in
theorem hdσ'_keep [Kraken.Labels] {env : Env} {x : Sym} {j : Nat} (hj : j < 150 ∨ 154 < j) :
    gOf [(150, .lit 1), (152, .var 152), (153, .lit 1), (154, x)] env j = env.vars j := by
  have e : ([(150, .lit 1), (152, .var 152), (153, .lit 1), (154, x)] : List (Nat × Sym)).lookup j = none := by
    simp [List.lookup, show (j == 150) = false by simp; omega, show (j == 152) = false by simp; omega,
      show (j == 153) = false by simp; omega, show (j == 154) = false by simp; omega]
  simp [gOf, sv, e, Sym.eval]

omit [Host] in
theorem resσ'_keep [Kraken.Labels] {env : Env} {j : Nat} (hj : j ≠ 150 ∧ j ≠ 151) :
    gOf [(150, .lit 1), (151, .var 151)] env j = env.vars j := by
  have e : ([(150, .lit 1), (151, .var 151)] : List (Nat × Sym)).lookup j = none := by
    simp [List.lookup, show (j == 150) = false by simp; omega, show (j == 151) = false by simp; omega]
  simp [gOf, sv, e, Sym.eval]

omit [Host] in
/-- A new block's bytes are memory the body may change (`Hp`): the runtime's or unmapped at the
entry, an entry line's, or in a block the call may free (an argument's). -/
theorem handed_hp [Kraken.Labels] {σ : RtState} {d : MachineData} {p : BitVec 64} {n : Nat}
    (hh : Handed S σ0 σ (a.freed T sc) m0 d p n) {g : Nat → BitVec 64} {x : BitVec 64} (hx : InRange p n x) :
    Hp S σ0 T pool wp sc a m0 g x := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
  rcases (handed_heap hh hi).1 with (h | h | ⟨j, hj, h⟩) | h
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨j, hj, .inr h⟩)))))
  · exact .inr (freed_regions h)

/-- **`ml → mk`**, the block not null (`hcond`): the block own region 1, born (`fresh_born`: handed
out during the call, apart from the `ProverState`); `PMk`. -/
theorem ml_mk (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.ml
      (fun g d => Base m0 g d ∧ PMl rt S σ0 m0 T pool wp cell dtpoff sc a sp bytes g d) g st)
    (hm : Match (BIN.ml.envAt k g st.data) BIN.wkMl.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + BIN.mk.i))
    (hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 181) (.var 181)) (.lit 0)).eval
      (BIN.ml.envAt k g st.data) = false) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.mk
      (fun g d => Base m0 g d ∧ PMk rt S σ0 m0 T pool wp cell dtpoff sc a (sampled sp).1 (sampled sp).2 bytes g d)
      (gOf (srcσ BIN.wkMl.S1 []) (BIN.ml.envAt k g st.data)) st' := by
  have hb := hA.p.1
  obtain ⟨hpr, hbl, hy, hv, hal8⟩ := hA.p.2
  have hfx := hA.fixed
  have hAs : Std BIN.ml := cut2_std
  have hBs : Std BIN.mk := cut2_std
  have hok := BIN.okMlMk
  rw [BIN.mlMk.1] at hok ⊢
  let env := BIN.ml.envAt k g st.data
  have hg : ∀ j, gOf [] env j = g j := fun j => by rw [gOf_nil]; rfl
  have h181 : g 181 ≠ 0 := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64] at hcond
    rw [show env.vars 181 = g 181 from rfl, BitVec.and_self] at hcond
    simpa using hcond
  have hso := hm.sameOutside_within hA.wf BIN.mlMk.2.1
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hfx hb (by decide) h
  have hb' : Base m0 (gOf [] env) st'.data := Base.next (fun j _ => hg j) hb (hm.df.trans hb.df)
  have hhdr := psHdr_not hpre fun x h => .inl (hR x h)
  /- the block: new, as `malloc`'s non-null leaf gives -/
  have hpr1 := hpr.mapX (X' := fun σ g d => NewPt S σ0 m0 T sc a (g 181) σ g d)
    fun σ _ hx => hx.resolve_left h181
  have hpr' := PR.stack hpre hpr1 hb' (fun j _ => hg j) hso hk hR
    (X := fun σ g d => NewPt S σ0 m0 T sc a (g 181) σ g d) fun σ _ hcb hx => by
      show NewPt S σ0 m0 T sc a (gOf [] env 181) σ (gOf [] env) st'.data
      rw [hg 181]
      exact hx.frame hso hk hhdr hcb
  obtain ⟨σ, -, -, -, -, -, -, hnew⟩ := hpr'.rt
  have hh : Handed S σ0 σ (a.freed T sc) m0 st'.data (g 181) 24 := by
    have := hnew.2.1
    rwa [hg 181] at this
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hreg0 : env.regions[own 0]? = some (g 3, 288) :=
    regions_some (show BIN.ml.rs[own 0]? = some (3, 288) from rfl)
  have h8 : env.regions[8]? = some (g 24, 3072) := by
    rw [show env.regions = BIN.ml.regions g from rfl, hAs.region g (by decide)]; rfl
  /- the values at 2944, unwritten -/
  have hv' : EsAt st'.data.dmem (gOf [] env 24 + BitVec.ofNat 64 2944) (binVals a (sampled sp).1) := by
    rw [hg 24]
    refine ⟨hv.1, fun i hi => ?_⟩
    have hi' : i < 72 := by rw [esBytes_length, show (binVals a (sampled sp).1).length = 3 from rfl] at hi; exact hi
    rw [addr_add, hm.mem 8 (g 24) 3072 h8 (2944 + i) (by omega)]
    unfold memByte
    rw [BIN.mlMk.2.2 i hi', ← addr_add]
    exact hv.2 i hi
  refine pstep hpre hS hAs hBs hA hm hpc hok (by decide) (fun q hq => ?_) ?_ (ps_alias rfl rfl)
    (fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [BIN.mk, BIN.cutB, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil))
    ⟨hpr', BinL.congr (fun j _ _ => hg j) hbl, fun j => (hg _).trans (hy j), hv', by rw [hg 181]; exact h181,
      by rw [hg 181]; exact hal8⟩
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`
    simp only [show BIN.ml.dirty.tail = [(24, 0, 1)] from rfl, lims, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) (hg taskG) h)
    · exact .inl rfl
    · exact .inl rfl
    · refine .inr fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ => .inr (.inr ?_)
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := BIN.ml) hrb) (by decide)
  · -- the block: own region 1, born, handed out during the call, apart from the `ProverState`
    intro r hr b n hrb
    have hr27 := regions_lt (B := BIN.mk) hrb
    rw [show BIN.mk.rs.length = 27 from rfl] at hr27
    obtain rfl : r = own 1 := by unfold own; omega
    rw [regions_some (show BIN.mk.rs[own 1]? = some (181, 24) from rfl)] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    rw [hg 181]
    refine fresh_born hpre hS hAs hBs (fun r hr => by
        rw [show BIN.ml.born = [8, 9] from rfl] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        omega) hA (fun j _ => hg j) hb' (cut3_task _) (by rw [hg taskG]; exact hpr.task) (by decide) (by decide)
      hh.1 hh.2.1 (fun i hi => ?_) fun r2 b2 n2 hne h24 _ hrb2 => ?_
    · rcases (hh.2.2 i hi).1 with h | h | ⟨r, hr, hxr⟩
      · exact .inl h
      · exact .inr (.inl h)
      · simp only [List.mem_append] at hr
        rcases hr with (hr | hr) | hr
        · exact .inr (.inr (.inl ⟨r, List.mem_append_left _ hr, hxr⟩))
        · exact .inr (.inr (.inl ⟨r, List.mem_append_right _ hr, hxr⟩))
        · exact .inr (.inr (.inr ⟨r, hr, hxr⟩))
    · have hl := regions_lt (B := BIN.mk) hrb2
      rw [show BIN.mk.rs.length = 27 from rfl] at hl
      obtain rfl : r2 = own 0 := by unfold own at hne ⊢; omega
      rw [regions_some (show BIN.mk.rs[own 0]? = some (3, 288) from rfl)] at hrb2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
      rw [hg 3, h3]
      exact LayoutTables.apart_of_sep (Q := fun x => RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x)
        (by decide) (by decide) (fun i hi => (handed_heap hh hi).1)
        fun i hi => psRc_not_heap hpre (.inl (inRange_add_self hi))

/-- **`mk`'s leaf that frees the old point never runs**: the old point is the empty one of capacity
`0` (`BinG`), so its test `80(%rsp) = 0` holds. -/
theorem mk_free_never {y : E} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {d : MachineData}
    (h : PMk rt S σ0 m0 T pool wp cell dtpoff sc a y sp bytes g d) :
    (SBool.cmp .eq .W64 (.var 150) (.lit 0)).eval (BIN.mk.envAt k g d) = true := by
  have h0 : g 150 = 0 := h.2.1.1.2.1
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64]
  rw [show (BIN.mk.envAt k g d).vars 150 = g 150 from rfl, h0]
  decide

/-- **`mk → nx`**: the challenge's limbs stored in the new block (`PR.frameB` across the block's
writes), the block the point's `Vec` of capacity `1` holding `[y]` (`NewPt.pointAt`); the layer below
(ghost 152) `D - 1`. -/
theorem mk_nx (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {y : E} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.mk
      (fun g d => Base m0 g d ∧ PMk rt S σ0 m0 T pool wp cell dtpoff sc a y sp bytes g d) g st)
    (hm : Match (BIN.mk.envAt k g st.data) BIN.wkMk.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + BIN.nx.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.nx
      (fun g d => Base m0 g d ∧ PNx rt S σ0 m0 T pool wp cell dtpoff sc a y sp bytes g d)
      (gOf (srcσ BIN.wkMk.S0 BIN.σNx) (BIN.mk.envAt k g st.data)) st' := by
  have hb := hA.p.1
  obtain ⟨hpr, hbl, hy, hv, h181nz, hal8⟩ := hA.p.2
  have hfx := hA.fixed
  have hAs : Std BIN.mk := cut2_std
  have hok := BIN.okMkNx
  rw [BIN.mkNx.1] at hok ⊢
  let env := BIN.mk.envAt k g st.data
  let g' := gOf [(151, .ptr (own 1) 0), (152, .var 155)] env
  have hg : ∀ j, j ≠ 151 ∧ j ≠ 152 → g' j = g j := fun j hj => nxσ_keep hj
  have hgg : ∀ j, BaseG j → g' j = g j := fun j hj => gOf_base (by decide) hj
  have hreg1 : env.regions[own 1]? = some (g 181, 24) :=
    regions_some (show BIN.mk.rs[own 1]? = some (181, 24) from rfl)
  have h151 : g' 151 = g 181 := by
    show env.base (own 1) + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hreg1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have h152 : g' 152 = g 155 := rfl
  obtain ⟨σ, -, -, -, -, -, -, hnew⟩ := hpr.rt
  have hh := hnew.2.1
  have hnw : (g 181).toNat + 24 ≤ 2 ^ 64 := hh.2.1
  have hheap : ∀ x, InRange (g 181) 24 x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x :=
    fun x hx => by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
      exact (handed_heap hh hi).1
  /- the writes: the block's 24 bytes -/
  have hso := hm.sameOutside_within hA.wf BIN.mkNx.2.2.1
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hRb : ∀ x, InLim env [(own 1, 0, 24)] x → InRange (g 181) 24 x := fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ => by
    obtain rfl := List.mem_singleton.mp hq
    rw [hreg1] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    exact (inRange_iff hnw).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩
  have hhdr : ∀ i < 16, ¬InLim env [(own 1, 0, 24)] (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := fun i hi hx =>
    psRc_not_heap hpre (.inl (inRange_add_self (show 240 + i < 288 by omega))) (hheap _ (hRb _ hx))
  have hb' : Base m0 g' st'.data := Base.next hgg hb (hm.df.trans hb.df)
  have hpr' := PR.frameB hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj | ⟨hj1, hj2⟩
        · decide
        · decide
        · fin_cases t <;> decide
        · omega
        · interval_cases j <;> decide))
      hso hk (bs := [(g 181, 24)]) (fun x hx => .inr (.inr (.inr ⟨_, List.mem_singleton_self _, hRb x hx⟩)))
      (fun σ hx c hc => by
        obtain rfl := List.mem_singleton.mp hc
        exact ⟨hx.1, hx.2.1, fun b hcb _ e => hx.2.2.1 (e ▸ hcb)⟩)
      hhdr hpr.rest (fun σ hrt hx hp => PsAt.newBlk hpre hp hrt.2.1.1 hx hso hk fun x h => .inr (hRb x h))
      fun σ _ hcb hx => by
        show NewPt S σ0 m0 T sc a (g' 181) σ g' st'.data
        rw [hg 181 (by decide)]
        exact hx.frame hso hk hhdr hcb
  /- the block holds `[y]` -/
  have hes : EsAt st'.data.dmem (g 181) [y] := LayoutTables.esAt_of_limbs hnw fun j => by
    have hw := word_at hm hreg1 (off := 8 * j.val) (by omega) (BIN.mkNx.2.1 j.val j.isLt)
    have hu := ProverAsm.Bus.X64.usizeAt_of_bytes hw
    rwa [show (Sym.var (178 + j.val)).eval env = g (178 + j.val) from rfl, hy j] at hu
  have hpr'' := hpr'.mapX (X' := fun σ g d => PointAt S σ0 m0 T sc a 1 (g 151) [y] σ g d) fun σ _ hx => by
    show PointAt S σ0 m0 T sc a 1 (g' 151) [y] σ g' st'.data
    have hx' : NewPt S σ0 m0 T sc a (g 181) σ g' st'.data := by
      have := hx; rwa [show g' 181 = g 181 from hg 181 (by decide)] at this
    rw [h151]
    exact hx'.pointAt hes
  /- the layers: `D - 1` below, `D` odd, R12 `24 D - 8` -/
  obtain ⟨⟨hD, h150, h154⟩, hodd, -, h155, -⟩ := hbl
  have hD64 := hpr.D64
  have h1 : g 152 = g 155 + 1#64 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, h155, hD, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega)
  have h8 : env.regions[8]? = some (g 24, 3072) := by
    rw [show env.regions = BIN.mk.regions g from rfl, hAs.region g (by decide)]; rfl
  have hv' : EsAt st'.data.dmem (g' 24 + BitVec.ofNat 64 2944) (binVals a y) := by
    rw [hgg 24 (.inl (by omega))]
    refine ⟨hv.1, fun i hi => ?_⟩
    have hi' : i < 72 := by rw [esBytes_length, show (binVals a y).length = 3 from rfl] at hi; exact hi
    rw [addr_add, hm.mem 8 (g 24) 3072 h8 (2944 + i) (by omega)]
    unfold memByte
    rw [BIN.mkNx.2.2.2 i hi', ← addr_add]
    exact hv.2 i hi
  have hps := ps_mem (m0 := m0) (a := a)
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hreg0 : env.regions[own 0]? = some (g 3, 288) :=
    regions_some (show BIN.mk.rs[own 0]? = some (3, 288) from rfl)
  refine pstep hpre hS hAs cut2_std hA hm hpc hok (by decide) (fun q hq => ?_) (fresh2_none (by decide))
    (ps_alias rfl rfl) (fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil))
    ⟨hpr'', by show (g' 152).toNat = _; rw [h152]; exact h155, hodd,
      by show g' 154 + 8#64 = (g' 152 + 1#64) * 24#64; rw [hg 154 (by decide), h152, ← h1]; exact h154, hv',
      by show g' 151 ≠ 0; rw [h151]; exact h181nz, by show (g' 151).toNat % 8 = 0; rw [h151]; exact hal8⟩
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`, the block
    simp only [show BIN.mk.dirty.tail = [(24, 0, 1)] from rfl, lims, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
    · refine .inr fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ => .inr (.inr ?_)
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
    · exact .inr fun x h => .inr (handed_hp hh (hRb x h))

/-- **`nx → hd`**, a layer left (`hcond`): at the layer `D - 1` (even) with the point `vec![y]`
(capacity `1`, length `1`), R12 `24` less: `PHd` at `binS`. -/
theorem nx_hd (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {y : E} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.nx
      (fun g d => Base m0 g d ∧ PNx rt S σ0 m0 T pool wp cell dtpoff sc a y sp bytes g d) g st)
    (hm : Match (BIN.nx.envAt k g st.data) BIN.wkNx.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + BIN.hd.i))
    (hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 152) (.var 152)) (.lit 0)).eval
      (BIN.nx.envAt k g st.data) = false) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.hd
      (fun g d => Base m0 g d ∧ PHd rt S σ0 m0 T pool wp cell dtpoff sc a (binS a y) sp bytes g d)
      (gOf (srcσ BIN.wkNx.S0 BIN.σNxHd) (BIN.nx.envAt k g st.data)) st' := by
  have hb := hA.p.1
  obtain ⟨hpr, h152, hodd, h154, hv, -⟩ := hA.p.2
  have hfx := hA.fixed
  have hAs : Std BIN.nx := cut2_std
  have hok := BIN.okNxHd
  rw [BIN.nxOut.1] at hok ⊢
  let env := BIN.nx.envAt k g st.data
  let g' := gOf [(150, .lit 1), (152, .var 152), (153, .lit 1),
    (154, .bin .add .W64 (.lit 18446744073709551592) (.var 154))] env
  have hg : ∀ j, j < 150 ∨ 154 < j → g' j = g j := fun j hj => hdσ'_keep hj
  have hgg : ∀ j, BaseG j → g' j = g j := fun j hj => gOf_base (by decide) hj
  have e150 : g' 150 = 1#64 := rfl
  have e151 : g' 151 = g 151 := rfl
  have e152 : g' 152 = g 152 := rfl
  have e153 : g' 153 = 1#64 := rfl
  have e154 : g' 154 = 18446744073709551592#64 + g 154 := rfl
  have h0 : g 152 ≠ 0 := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64] at hcond
    rw [show env.vars 152 = g 152 from rfl, BitVec.and_self] at hcond
    simpa using hcond
  have hpos : 0 < (g 152).toNat := by
    rcases Nat.eq_zero_or_pos (g 152).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
    · exact h
  have hso := hm.sameOutside_within hA.wf BIN.nxOut.2.2.1
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hfx hb (by decide) h
  have hb' : Base m0 g' st'.data := Base.next hgg hb (hm.df.trans hb.df)
  have hpr' := PR.stack hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj | ⟨hj1, hj2⟩
        · decide
        · decide
        · fin_cases t <;> decide
        · omega
        · interval_cases j <;> decide))
      hso hk hR (X := fun σ g d => PointAt S σ0 m0 T sc a 1 (g 151) [y] σ g d) fun σ _ hcb hx => by
        show PointAt S σ0 m0 T sc a 1 (g' 151) [y] σ g' st'.data
        rw [e151]
        exact PointAt.stack hx hso hk hR (psHdr_not hpre fun x h => .inl (hR x h)) hcb
  have hpr'' := hpr'.mapX (X' := fun σ g d => PointAt S σ0 m0 T sc a (g 150) (g 151) (binS a y).point σ g d)
    fun σ _ hx => by
      show PointAt S σ0 m0 T sc a (g' 150) (g' 151) [y] σ g' st'.data
      rw [e150]
      exact hx
  have h8 : env.regions[8]? = some (g 24, 3072) := by
    rw [show env.regions = BIN.nx.regions g from rfl, hAs.region g (by decide)]; rfl
  have hv' : EsAt st'.data.dmem (g' 24 + BitVec.ofNat 64 2944) (binVals a y) := by
    rw [hgg 24 (.inl (by omega))]
    refine ⟨hv.1, fun i hi => ?_⟩
    have hi' : i < 72 := by rw [esBytes_length, show (binVals a y).length = 3 from rfl] at hi; exact hi
    rw [addr_add, hm.mem 8 (g 24) 3072 h8 (2944 + i) (by omega)]
    unfold memByte
    rw [BIN.nxOut.2.2.2.2.2 i hi', ← addr_add]
    exact hv.2 i hi
  have hps := ps_mem (m0 := m0) (a := a)
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hreg0 : env.regions[own 0]? = some (g 3, 288) :=
    regions_some (show BIN.nx.rs[own 0]? = some (3, 288) from rfl)
  have hDg : (g' 152).toNat = a.D - 1 := h152
  refine pstep hpre hS hAs cut2_std hA hm hpc hok (by decide) (fun q hq => ?_) (fresh2_none (by decide))
    (ps_alias rfl rfl) (fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil))
    ⟨⟨by rw [hDg]; exact hpr'', by show 0 < (g' 152).toNat; rw [e152]; exact hpos, by rw [hDg]; omega,
      by show (g' 153).toNat = _; rw [e153]; rfl, hv',
      .inr (by rw [hDg]; omega), by rw [hDg]; show 1 = _; omega, fun h => absurd (hDg ▸ h) (by omega), rfl⟩, ?_⟩
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`
    simp only [show BIN.nx.dirty.tail = [(24, 0, 1)] from rfl, lims, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
    · refine .inr fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ => .inr (.inr ?_)
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := BIN.nx) hrb) (by decide)
  · -- R12: `24 (D - 1) - 8`
    show g' 154 + 8#64 = g' 152 * 24#64
    rw [e154, e152, BitVec.add_assoc, h154, BitVec.add_mul, BitVec.one_mul,
      BitVec.add_comm (18446744073709551592#64), BitVec.add_assoc,
      show (24#64 : BitVec 64) + 18446744073709551592#64 = 0#64 from rfl, BitVec.add_zero]

/-- **`nx → res`**, at the leaves (`hcond`, `D = 1`): the walk done at `binS`, the point `vec![y]`
(capacity `1`, length `1` at 80): `PRes`; the result the new region (own region 0, the entry's RDI,
`res_apart`), its pointer the word at 2912. -/
theorem nx_res (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {y : E} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.nx
      (fun g d => Base m0 g d ∧ PNx rt S σ0 m0 T pool wp cell dtpoff sc a y sp bytes g d) g st)
    (hm : Match (BIN.nx.envAt k g st.data) BIN.wkNx.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + res.i))
    (hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 152) (.var 152)) (.lit 0)).eval
      (BIN.nx.envAt k g st.data) = true) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) res
      (fun g d => Base m0 g d ∧ PRes rt S σ0 m0 T pool wp cell dtpoff sc a (binS a y) sp bytes g d)
      (gOf (srcσ BIN.wkNx.S0 BIN.σNxRes) (BIN.nx.envAt k g st.data)) st' := by
  have hb := hA.p.1
  obtain ⟨hpr, h152, hodd, -, hv, hnz, hal8⟩ := hA.p.2
  have hfx := hA.fixed
  have hAs : Std BIN.nx := cut2_std
  have hBs : Std res := cut2_std
  have hok := BIN.okNxRes
  rw [BIN.nxOut.2.1] at hok ⊢
  let env := BIN.nx.envAt k g st.data
  let g' := gOf [(150, .lit 1), (151, .var 151)] env
  have hg : ∀ j, j ≠ 150 ∧ j ≠ 151 → g' j = g j := fun j hj => resσ'_keep hj
  have hgg : ∀ j, BaseG j → g' j = g j := fun j hj => gOf_base (by decide) hj
  have e150 : g' 150 = 1#64 := rfl
  have e151 : g' 151 = g 151 := rfl
  have hz : g 152 = 0 := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64] at hcond
    rw [show env.vars 152 = g 152 from rfl, BitVec.and_self] at hcond
    simpa using hcond
  have hD1 : a.D - 1 = 0 := by rw [← h152, hz]; rfl
  have hso := hm.sameOutside_within hA.wf BIN.nxOut.2.2.1
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hfx hb (by decide) h
  have hb' : Base m0 g' st'.data := Base.next hgg hb (hm.df.trans hb.df)
  have hpr' := PR.stack hpre hpr hb'
      (fun j hj => hg j (by
        rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj | ⟨hj1, hj2⟩
        · decide
        · decide
        · fin_cases t <;> decide
        · omega
        · interval_cases j <;> decide))
      hso hk hR (X := fun σ g d => PointAt S σ0 m0 T sc a 1 (g 151) [y] σ g d) fun σ _ hcb hx => by
        show PointAt S σ0 m0 T sc a 1 (g' 151) [y] σ g' st'.data
        rw [e151]
        exact PointAt.stack hx hso hk hR (psHdr_not hpre fun x h => .inl (hR x h)) hcb
  have h8 : env.regions[8]? = some (g 24, 3072) := by
    rw [show env.regions = BIN.nx.regions g from rfl, hAs.region g (by decide)]; rfl
  have hv' : EsAt st'.data.dmem (g' 24 + BitVec.ofNat 64 2944) (binVals a y) := by
    rw [hgg 24 (.inl (by omega))]
    refine ⟨hv.1, fun i hi => ?_⟩
    have hi' : i < 72 := by rw [esBytes_length, show (binVals a y).length = 3 from rfl] at hi; exact hi
    rw [addr_add, hm.mem 8 (g 24) 3072 h8 (2944 + i) (by omega)]
    unfold memByte
    rw [BIN.nxOut.2.2.2.2.2 i hi', ← addr_add]
    exact hv.2 i hi
  /- the point's length `1` at 80 -/
  have h80 : UsizeAt st'.data.dmem (off (g 24) 80) 1 := by
    have hu := ProverAsm.Bus.X64.usizeAt_of_bytes (word_at hm h8 (off := 80) (by omega) BIN.nxOut.2.2.2.1)
    rw [show (Sym.lit 1).eval env = 1#64 from rfl] at hu
    exact hu
  /- the result's word at 2912: the result's pointer (ghost 5) -/
  have h2912 : UsizeAt st'.data.dmem (off (g 24) 2912) (g 5).toNat :=
    usize_unwritten hm h8 (by omega) BIN.nxOut.2.2.2.2.1
      (BL.known_usize hA (by rfl) (o := 2912) (v := .var 5) (by decide))
  have h5 : g 5 = reg m0 .rdi := hfx.regs .rdi
  have hr := res_mem (m0 := m0) (a := a)
  have hRr : ∀ i < 96, InRegions (a.regions m0) (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi =>
    ⟨_, hr, inRange_add_self hi⟩
  obtain ⟨hL, hF⟩ := res_apart hpre
  have hps := ps_mem (m0 := m0) (a := a)
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hreg0 : env.regions[own 0]? = some (g 3, 288) :=
    regions_some (show BIN.nx.rs[own 0]? = some (3, 288) from rfl)
  refine pstep hpre hS hAs hBs hA hm hpc hok (by decide) (fun q hq => ?_) ?_ ?_ (fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [res, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil))
    ⟨?_, by show UsizeAt _ (off (g' 24) 80) _; rw [hgg 24 (.inl (by omega))]; exact h80, hv',
      by show g' 151 ≠ 0; rw [e151]; exact hnz, by show (g' 151).toNat % 8 = 0; rw [e151]; exact hal8, rfl⟩
  · -- the writes: the stack, `IN_TASK`'s byte, the `ProverState`
    simp only [show BIN.nx.dirty.tail = [(24, 0, 1)] from rfl, lims, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide) (hg taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
    · refine .inr fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ => .inr (.inr ?_)
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := BIN.nx) hrb) (by decide)
  · -- the new region: the result, an argument's
    intro r hr25 b n hrb
    change (res.regions g')[r]? = some (b, n) at hrb
    have hr26 : r < 26 := (show res.rs.length = 26 by decide) ▸ regions_lt hrb
    obtain rfl : r = 25 := by omega
    rw [regions_some (show res.rs[25]? = some (5, 96) from rfl)] at hrb
    obtain ⟨hb5, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    obtain rfl : b = reg m0 .rdi := hb5.symm.trans ((hgg 5 (.inl (by omega))).trans h5)
    refine ⟨fun i hi => hm.kept_ro hA.wf _ (hA.kept _ (hpre.2.2.2.2.1 i hi)), (region_ok hpre hr).1,
      fun r2 b2 n2 hne hrb2 _ => ?_, fun _ i hi hout => ?_, fun h => absurd h (by decide)⟩
    · change (res.regions g')[r2]? = some (b2, n2) at hrb2
      have hr2 : r2 < 26 := (show res.rs.length = 26 by decide) ▸ regions_lt hrb2
      rcases (show r2 < 24 ∨ r2 = 24 by omega) with h24 | rfl
      · exact arg_apart_base hpre hS hAs hBs hA hgg hb' (by decide) hRr (region_ok hpre hr).2 hL h24 hrb2
      · rw [show (res.regions g')[24]? = some (g' taskG, 1) from cut3_task _] at hrb2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb2)
        refine LayoutTables.apart_of_sep (Q := InRegions (a.regions m0)) (by decide) Nat.one_pos hRr fun i hi hx => ?_
        obtain rfl : i = 0 := by omega
        rw [hg taskG (by decide), hpr.task, BitVec.add_zero] at hx
        exact task_not_heapy hpre (.inr (.inr (.inl hx)))
    · have hs := pre_stack hpre
      have hS0 := hs.1
      rcases hout with h | h | h | h | h
      · exact regions_not_own hpre (hRr i hi) h
      · rw [below_iff hs (by omega)] at h
        exact regions_not_stack hpre (hRr i hi) ((scratchRet_iff hs).mpr ⟨h.1, by omega⟩)
      · exact hF i hi h
      · exact line_not_regions hpre h hr (inRange_add_self hi)
      · exact ParkerW.not_regions hpre h hr (inRange_add_self hi)
  · -- the alias: the result's pointer at 2912
    intro q hq
    simp only [res, cut3, cut2, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    let env' := res.envAt k g' st'.data
    have h8' : env'.regions[8]? = some (g 24, 3072) := by
      rw [show env'.regions = res.regions g' from rfl, hBs.region g' (by decide),
        ← show g' 24 = g 24 from hgg 24 (.inl (by omega))]; rfl
    show (Sym.load 8 2912 8).eval env' = env'.base (own 0) + BitVec.ofInt 64 0
    rw [Env.base_eq (show env'.regions[own 0]? = _ from regions_some (show res.rs[own 0]? = some (5, 96) from rfl)),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show g' 5 = g 5 from hgg 5 (.inl (by omega))]
    show env'.load 8 2912 8 = g 5
    rw [ProverAsm.Bus.X64.Coarsen.load_usize h8' h2912, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · -- `PR` at the leaves: the walk done, the point `vec![y]`
    have hpr'' := hpr'.mapX (X' := fun σ g d => PointAt S σ0 m0 T sc a (g 150) (g 151) (binS a y).point σ g d)
      fun σ _ hx => by
        show PointAt S σ0 m0 T sc a (g' 150) (g' 151) [y] σ g' st'.data
        rw [e150]
        exact hx
    rwa [hD1] at hpr''

end

end

end ProverAsm.Bus.X64.Products.R
