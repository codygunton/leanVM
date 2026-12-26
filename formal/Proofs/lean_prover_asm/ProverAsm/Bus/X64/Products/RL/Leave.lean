module

public import ProverAsm.Bus.X64.Products.RL.Step
public import ProverAsm.Contract.Bus.Callees

/-!
# `gkr::prove_products_with`: `RL`'s calls of `leave_groups`

`rl_leaveGroups`: a call of `QuaternaryLayerState::leave_groups` between two `Plain` cuts, `PR` carried, from its
contract (`LeaveGroupsSpec`). The caller holds the tree's state (`TreeHeld`): its `Vec`s in memory (`LayerAt`), their
blocks (the rows', the groups', the spare groups', the runs') live, pairwise different, each a `Blk`, none a scratch's
line. After the call the three old blocks may be gone, and the new rows' block is a live `Blk`.
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN
open ProverAsm.Commit.X64 (unm_of_kept)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)
open ProverAsm.Contract.Bus.Callees (Layer LayerBufs LeaveGroupsSpec LeaveGroupsPre LeaveGroupsPost
  leaveGroupsLabel)

set_option Elab.async false

@[expose] public section

/-- **A tree's state that the caller holds**: the model's `st` at `p`, its `Vec`s in the buffers `b` (`LayerAt`), their
blocks live, allowed by `bk` (`Blk`), pairwise different, none a scratch's line (`Owns`); its runs sorted by their start
(the leaves' runs are, and `coarsen` keeps the order) and every group they do not cover written (by the round's
`fold`, as
its SAFETY comment says). -/
structure TreeHeld (bk : BitVec 64 × Nat → Prop) (T : Nat) (sc : Scratches) (p : BitVec 64) (st : Layer)
    (b : LayerBufs) (σ : RtState) (d : DataMem) : Prop where
  layer : ProverAsm.Contract.Bus.Callees.LayerAt d p b st
  owns : Owns bk T sc b.blocks σ d
  sorted : st.ones.Pairwise fun r r' => r.1 ≤ r'.1
  written : ∀ i (h : i < st.groups.size),
    ProverAsm.Model.Gkr.Vertical.covered st.ones (16 * i) (16 * i + 16) = false → st.groups[i] ≠ none

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A live `Blk` at a runtime call** entered from the local area's base: off the callee's stack, none of the
runtime's, apart from its GOT slots. -/
theorem Blk.region (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat} (hSr : Sr + 3200 ≤ S)
    {l : BitVec 64} (hl : LocOk m0 l) {σ : RtState} {d : MachineData} (hd : rspOf d = l - 8#64)
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hB : Blk σ0 m0 T pool wp cell sc a b) :
    OffStack d Sr b.1 b.2 ∧ (∀ i < b.2, ¬σ.own (off b.1 i)) ∧ GotApart b.1 b.2 := by
  have hm := hrt.2.1.1.2.2 b hb
  refine ⟨⟨hm.2.1, ?_⟩, hrt.2.1.1.1 b hb, hrt.2.1.2.2.1 b hb⟩
  exact LayoutTables.apart_of_sep (Q := fun y => ¬scratchRet m0 S y) hm.2.2.2.2.1 (by omega)
    (fun i hi => rtMemT_not_stack hpre (hB.1 _ (ProverAsm.Commit.X64.inRange_add _ hi)).2)
    fun i hi h => h (callee_stack hpre hSr hl hd (ProverAsm.Commit.X64.inRange_add _ hi)).1

omit [Host] in
/-- Different live blocks are pairwise apart. -/
theorem live_pairwise {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {bs : List (BitVec 64 × Nat)}
    (hnd : bs.Nodup) (hbs : ∀ b ∈ bs, b ∈ σ.live) : bs.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
  have : Std.Symm fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2 :=
    ⟨fun _ _ h => ProverAsm.Commit.X64.Apart.symm h⟩
  exact hnd.pairwise_of_forall_ne fun b hb b' hb' hne => hla.2.1.forall (hbs b hb) (hbs b' hb') hne

/-- **A handed-out block is a `Blk`**: `Blk.handed`, the live blocks after the call given by membership. -/
theorem Blk.handed_mem (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat} (hSr : Sr + 3200 ≤ S)
    {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData} (hd : rspOf d1 = l - 8#64)
    (hk0 : Kept m0.dmem d1.dmem) {σ σ' : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (hlive : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live)
    (hpool : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d1.dmem) {q : BitVec 64} {n : Nat} (hn : 0 < n)
    (hh : Handed Sr σ σ' (fun _ => False) d1 d2 q n) : Blk σ0 m0 T pool wp cell sc a (q, n) := by
  obtain ⟨lines, hpr, -⟩ := hpool
  refine ⟨fun x hx => ?_, fun b hb h1 h2 he => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    rcases (hh.2.2 i hi).1 with ho | hu | hg
    · exact ⟨fun hf => foot_not_pool hpre hSr hl hd hrt hpr hf (.inl ho), hrt.2.2 _ ho⟩
    · exact ⟨fun hf => foot_not_pool hpre hSr hl hd hrt hpr hf (.inr (.inr hu)),
        .inl (.inr (.inl (unm_of_kept hk0 hu)))⟩
    · exact hg.elim
  · /- a block live before the call was mapped and none of the runtime's -/
    have hb' : (q, n) ∈ σ.live := he ▸ hlive b hb h1 h2
    rcases (hh.2.2 0 hn).1 with ho | hu | hg
    · exact hrt.2.1.1.1 _ hb' 0 hn ho
    · have := (hrt.2.1.1.2.2 _ hb').1 0 hn
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · exact hg

/-- **The constant `1` at a runtime call** from a `Plain` cut whose leaf writes only the stack: in place (`E.rodataIn`),
off the callee's stack, none of the runtime's (`E.rodata_not`). -/
theorem one_call (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S)
    {A : Cut2} (hAp : Plain A) {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    (h41 : g 41 = sc.tbs 0 + addrOf inTaskDtpoffLabel) {d1 : MachineData} {W : BitVec 64 → Prop}
    (hso : SameOutside st.data.dmem d1.dmem W) (hW : ∀ x, W x → scratchRet m0 S x) (hr : rspOf d1 = g 24 - 8#64)
    {σ : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) :
    LayoutTables.ConstsAt σ Sr [] [(oneLabel, (1 : LeanVM.Parameters.E))] d1 := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  have ht : (oneLabel, wordsLE [1, 0, 0]) ∈ productsRodata := by simp [productsRodata]
  have hlen : (wordsLE [1, 0, 0]).length = 24 := by decide +kernel
  have hro := E.rodataIn hpre hS hAp.std hA fun x hx hx' => by
    rw [hAp.dirty] at hx
    rw [hAp.task_eq hx, h41] at hx'
    exact hpre.2.2.2.2.2.2.2.2.2.1.2 _ hx'
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by unfold InRange; simp⟩
  obtain ⟨hby, hnw, -⟩ := hro _ ht
  have hx : ∀ i < 24, RodataBytes (addrOf oneLabel + BitVec.ofNat 64 i) := fun i hi =>
    ⟨_, List.mem_map_of_mem ht, inRange_add_self (by rw [hlen]; exact hi)⟩
  rw [hlen] at hnw
  have e : [(1 : LeanVM.Parameters.E)].flatMap LeanVM.Parameters.E.toBytes = wordsLE [1, 0, 0] := by decide +kernel
  refine ⟨⟨hnw, ?_⟩, ⟨hnw, ?_⟩, fun _ h => absurd h List.not_mem_nil, fun i hi ho => ?_⟩
  · rw [e]
    exact fun i hi => (hso _ fun h => (E.rodata_not hpre (hx i (hlen ▸ hi))).1 (hW _ h)).trans (hby i hi)
  · exact LayoutTables.apart_of_sep (Q := fun y => ¬scratchRet m0 S y) (by decide) (by omega)
      (fun i hi => (E.rodata_not hpre (hx i hi)).1)
      fun i hi h => h (callee_stack hpre hSr hA.p.1.loc hr (ProverAsm.Commit.X64.inRange_add _ hi)).1
  · obtain ⟨-, hno, hmap, -, hna, hnsc⟩ := E.rodata_not hpre (hx i hi)
    rcases hrt.2.2 _ ho with (h | h | h) | h
    · exact hno h
    · have e : m0.dmem.get? (addrOf oneLabel + BitVec.ofNat 64 i) = none := Option.isNone_iff_eq_none.mp h
      rw [e] at hmap
      cases hmap
    · exact hnsc (blocks_regions (line_blocks h))
    · exact hna (freed_regions h)

/-- **`leave_groups(state)` between two `Plain` cuts** (`LeaveGroupsSpec`, the call's label `leaveGroupsLabel`), `PR`
carried (`rl_callGS`), or a stop: the state the 104 bytes at offset `o` of the local area (RDI, the callee's range
`[(8, o, o + 104)]`), held by the caller (`hst`). After it the part's facts `X'` at `σ'` given its outcome: a state
without groups as it was, only the callee's stack written (`hX0`); else (`hX1`) the state of the model's `leaveGroups`
with its rows in the new live `Blk` at `q`, every live block but the three old ones kept. -/
theorem rl_leaveGroups (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) (hlv : LeaveGroupsSpec rt Sr) {A B : Cut2} (hAp : Plain A)
    (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell sc a X g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {l : Label} (hl : l = leaveGroupsLabel)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} {o : Nat} (ho : o + 104 ≤ 3072)
    (hok : callOk2 σs res resM A B p Sy lim [(8, o, o + 104)] [] = true) (hp : 26 ≤ p)
    (hkeys : KeepsBase σs = true) (hres : (exOf res resM).all keyOk = true)
    (hkeep : ∀ j, PRG j → σs.lookup j = none) (hex : ∀ j, PRG j → (exOf res resM).contains j = false)
    (hlim : ∀ q ∈ lim ++ [(8, o, o + 104)], StackLim q = true)
    (hrdi : Sy.reg .rdi = some (.ptr 8 (o : Int)))
    (hst : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data → ∃ ly b,
      TreeHeld (Blk σ0 m0 T pool wp cell sc a) T sc (reg st1.data .rdi) ly b σ st1.data.dmem)
    (hX0 : ∀ σ (st2 : MachineState) ly b, RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data →
      TreeHeld (Blk σ0 m0 T pool wp cell sc a) T sc (reg st1.data .rdi) ly b σ st1.data.dmem →
      CellsKept T sc st.data.dmem st2.data.dmem → ly.groups.size = 0 →
      SameOutside st1.data.dmem st2.data.dmem (scratch st1.data Sr) →
      X' σ (gC σs res resM (A.envAt k g st.data) st2.data) st2.data)
    (hX1 : ∀ σ σ' (st2 : MachineState) ly b q, RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data →
      TreeHeld (Blk σ0 m0 T pool wp cell sc a) T sc (reg st1.data .rdi) ly b σ st1.data.dmem →
      CellsKept T sc st.data.dmem st2.data.dmem → 0 < ly.groups.size →
      (∀ c ∈ σ.live, c ∉ b.old → c ∈ σ'.live) → (q, 1536 * ly.groups.size) ∈ σ'.live →
      Blk σ0 m0 T pool wp cell sc a (q, 1536 * ly.groups.size) →
      ProverAsm.Contract.Bus.Callees.LayerAt st2.data.dmem (reg st1.data .rdi)
        ⟨⟨BitVec.ofNat 64 (64 * ly.groups.size), q⟩, ⟨0, 64⟩, ⟨0, 64⟩, b.ones⟩
        (ProverAsm.Model.Gkr.LayerState.leaveGroups ly) →
      X' σ' (gC σs res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell sc a X' g d)
      (gC σs res resM (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  subst hl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAp.std hm hrsp
  have he8 : (A.envAt k g st.data).regions[8]? = some (g 24, 3072) := by
    show (A.regions g)[8]? = _
    rw [hAp.std.region g (by omega)]; rfl
  have hnw8 : (g 24).toNat + 3072 ≤ 2 ^ 64 := hA.wf.noWrap 8 _ _ he8
  have hbo : (g 24 + BitVec.ofNat 64 o).toNat = (g 24).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hrdi' : reg st1.data .rdi = g 24 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 8 + BitVec.ofInt 64 (o : Int) = _
    rw [hAp.std.base (by omega)]; rfl
  /- a byte of the state is in the callee's range, on the entry's stack -/
  have hstL : ∀ x, InRange (reg st1.data .rdi) 104 x → InLim (A.envAt k g st.data) [(8, o, o + 104)] x := fun x hx => by
    rw [hrdi', inRange_iff (by rw [hbo]; omega), hbo] at hx
    exact ⟨(8, o, o + 104), List.mem_singleton_self _, g 24, 3072, he8, by dsimp only; omega, by dsimp only; omega⟩
  have hstk : ∀ x, InRange (reg st1.data .rdi) 104 x → scratchRet m0 S x := fun x hx =>
    E.stackLim_scratch hpre hS hAp.std hA.fixed hA.p.1 (lim := [(8, o, o + 104)])
      (fun q hq => hlim q (List.mem_append_right _ hq)) (hstL x hx)
  refine rl_callGS hpre hS hSr hAp hAb hBp hA hm hrsp hpc hok hp hkeys hres hkeep hex (fun q hq => .inl (hlim q hq))
    fun σ hrt hlive hpool hc1 hx => ?_
  obtain ⟨ly, b, hT⟩ := hst σ hrt hx
  have hla : LiveApart σ st1.data.dmem := hrt.2.1.1
  have hold : ∀ c ∈ b.old, c ∈ b.blocks := fun c hc => List.mem_append_left _ hc
  obtain ⟨-, hnw, hown, hgot⟩ := stack_out hpre hS hSr hAp.std hA hk1 hr hrt (n := 104) ho
  have hreg : Regions σ st1.data Sr ((reg st1.data .rdi, 104) :: b.blocks) := by
    refine ⟨fun r hr' => ?_, List.pairwise_cons.mpr ⟨fun c hc => ?_, live_pairwise hla hT.owns.nodup
      fun c hc => (hT.owns.live c hc).1⟩⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · dsimp only
        rw [hrdi']
        exact ⟨⟨hnw, LayoutTables.apart_of_sep (Q := fun y => ¬scratchRet st1.data Sr y) (by decide) (by omega)
          (fun i hi => (hown i hi).2) fun i hi h => h (ProverAsm.Commit.X64.inRange_add _ hi)⟩,
          fun i hi => (hown i hi).1, hgot⟩
      · exact Blk.region hpre hSr hA.p.1.loc hr hrt (hT.owns.live r hr').1 (hT.owns.live r hr').2
    · have hB := (hT.owns.live c hc).2
      have hpos := (hla.2.2 c (hT.owns.live c hc).1).2.2.2.2.1
      exact LayoutTables.apart_of_sep (Q := scratchRet m0 S) (show 0 < 104 by decide) hpos
        (fun i hi => hstk _ (ProverAsm.Commit.X64.inRange_add _ hi))
        fun i hi h => rtMemT_not_stack hpre (hB.1 _ (ProverAsm.Commit.X64.inRange_add _ hi)).2 h
  refine ⟨LeaveGroupsPre rt Sr σ ly b, LeaveGroupsPost rt Sr σ ly b, fun m h => hlv σ ly b m h,
    ⟨callee_rtPreM hpre hSr hA.p.1.loc hr hk0 hrt, hT.layer, fun c hc => ?_, hreg, hT.sorted, hT.written,
      hm.df.trans hA.p.1.df, one_call hpre hS hSr hAp hA hA.p.2.inTask.2
        (hm.sameOutside_within hA.wf (E.writes_of_call hok)) (fun x hx => E.stackLim_scratch hpre hS hAp.std hA.fixed
          hA.p.1 (fun q hq => hlim q (List.mem_append_left _ hq)) hx) hr hrt⟩, fun st2 hq => ?_⟩
  · have hc' := (hT.owns.live c hc).1
    exact ⟨hc', (hla.2.2 c hc').1, (hla.2.2 c hc').2.1⟩
  obtain ⟨hq, hdf⟩ := hq
  by_cases hz : ly.groups.size = 0
  · rw [ite_eq_left hz] at hq
    obtain ⟨hpost, hso⟩ := hq
    exact ⟨σ, fun _ => False, fun _ => True, hpost, .same rfl, fun _ h => h.elim, fun _ h => h.elim, fun _ h _ => h,
      fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, hdf, fun hc => hX0 σ st2 ly b hrt hx hT hc hz hso⟩
  · rw [ite_eq_right hz] at hq
    obtain ⟨σ', q, hpost, -, hno, hkl, hnew, hq', hh, hly⟩ := hq
    have hn : 0 < 1536 * ly.groups.size := by omega
    have hBq := Blk.handed_mem hpre hSr hA.p.1.loc hr hk0 hrt hlive hpool hn hh
    have hBo : ∀ x, InRegions b.old x → ¬PoolFoot T pool wp cell sc x ∧
        (RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) := fun x ⟨c, hc, hxc⟩ =>
      (hT.owns.live c (hold c hc)).2.1 x hxc
    refine ⟨σ', fun x => InRange (reg st1.data .rdi) 104 x ∨ InRegions b.old x, (· ∉ b.old), hpost,
      fun c hc => (hnew c hc).elim .inl fun he => .inr fun x hxc => (hBq.1 x (by rw [he] at hxc; exact hxc)).2,
      fun x hx => hx.imp (hstL x) fun h => ⟨(hBo x h).2, (hBo x h).1⟩,
      fun x hx ho' => hx.elim (fun h => absurd ho' (hno x ⟨_, List.mem_singleton_self _, h⟩)) fun h => (hBo x h).2,
      hkl, fun c hc h1 h2 hco => (hT.owns.live c (hold c hco)).2.2 c hc h1 h2 rfl, fun lines hpr i hi h0 hco => ?_, hdf,
      fun hc => hX1 σ σ' st2 ly b q hrt hx hT hc (by omega) hkl hq' hBq hly⟩
    exact hT.owns.noLine.ne (hold _ hco) hpr hi h0 rfl

end

end

end ProverAsm.Bus.X64.Products.RL
