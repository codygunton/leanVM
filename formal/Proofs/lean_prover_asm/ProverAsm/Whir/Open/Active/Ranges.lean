module

public import ProverAsm.Whir.Open.Active.Find
public import ProverAsm.Whir.Open.Calls.GrowCopies
public import ProverAsm.Whir.Open.Stage
import all ProverAsm.Whir.Open.Active.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Target.Calls
import ProverAsm.Heavy

/-!
# The claims' ranges (x86-64)

`ranges_all`: from directive 2986 to 2997, each claim has the range of its blocks. `range_turn`: one claim, from 3033.

- `ranges_grown`: the full `Vec` of the ranges grows. `Built.push_range`: a range is written behind the last one.
-/

namespace ProverAsm.Whir.Open.Active

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverAsm.Whir.Open.Claims (go_reg go_word go_word' eqN ultN range_ex off_inj built_of_mid)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks

@[expose] public section

/-- A range at `p`. -/
def RangeAt (d : DataMem) (p : BitVec 64) (r : Nat × Nat) : Prop := UsizeAt d p r.1 ∧ UsizeAt d (off p 8) r.2

/-- **Directive 3033**: claims `c` on have no range yet. `gamma` is at `gp`. -/
structure AtRange [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (c : Nat) (gp : BitVec 64) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (rangeTerms a c) (openClaims a).2.1.toList ((5256, gp.toNat) :: rangeWords a pw) m
  size : (openClaims a).1.size = a.rest.length * blocks a
  count : c < a.rest.length
  rdi : reg m .rdi = off gp (24 * (c * blocks a) + 16)
  rsi : reg m .rsi = BitVec.ofNat 64 (blocks a)
  r8 : reg m .r8 = BitVec.ofNat 64 ((a.rest.length - c) * blocks a)
  rbx : reg m .rbx = off gp (24 * ((c + 1) * blocks a)) - 8#64
  rbp : reg m .rbp = BitVec.ofNat 64 (openLane a - 10)

/-- **Directive 2997**: each claim has its range. -/
structure AtRanged [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (rangeTerms a a.rest.length) (openClaims a).2.1.toList ((24, blocks a) :: (64, openLane a - 10) :: (varWords a ++ (midWords a pw).drop 2)) m
  size : (openClaims a).1.size = a.rest.length * blocks a
  r15 : reg m .r15 = a.stackVec
  rbp : reg m .rbp = BitVec.ofNat 64 (openLane a - 10)

/-- **Directive 3016**: the range `lo` to `hi` of claim `c` is known, and the `Vec` at `rp` has room for it. -/
structure AtRangePush [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (c : Nat) (gp : BitVec 64) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (rangeTerms a c) (openClaims a).2.1.toList
    ((5256, gp.toNat) :: (32, (off gp (24 * (c * blocks a) + 16)).toNat) :: (56, (a.rest.length - (c + 1)) * blocks a) :: rangeWords a pw) m
  room : ∃ rp cap, VecOfAt m.dmem (ofr m0 5272) rp 16 8 (RangeAt m.dmem) (rangeTerms a c).ranges ∧ UsizeAt m.dmem (ofr m0 5272) cap ∧ c < cap
  r14 : reg m .r14 = BitVec.ofNat 64 c
  r12 : reg m .r12 = BitVec.ofNat 64 (rangeOf (openClaims a).1 (blocks a) c).1
  r15 : reg m .r15 = BitVec.ofNat 64 (rangeOf (openClaims a).1 (blocks a) c).2
  rbx : reg m .rbx = off gp (24 * ((c + 1) * blocks a)) - 8#64
  rbp : reg m .rbp = BitVec.ofNat 64 (openLane a - 10)

/-- The end of the range, rounded up, as the code has it. -/
def hiSym : Sym := .ite (.cmp .ult .W64 (.var 19) (.bin .and .W64 (.bin .add .W64 (.lit 7) (.var 18)) (.lit 18446744073709551608))) (.var 19) (.bin .and .W64 (.bin .add .W64 (.lit 7) (.var 18)) (.lit 18446744073709551608))
/-- Its start, rounded down. -/
def loSym : Sym := .ite (.not (.cmp .eq .W64 (.var 20) (.var 18))) (.bin .and .W64 (.var 19) (.lit 18446744073709551608)) (.lit 0)

end

public section

theorem ranges_len (a : OpenArgs) (c : Nat) : (rangeTerms a c).ranges.length = c := by show ((List.range c).map _).length = c; simp

theorem rangeAt_eqs {d d' : DataMem} {p : BitVec 64} {r : Nat × Nat} (h : Eqs d d' p 16) (hx : RangeAt d p r) : RangeAt d' p r := rangeAt_keep h hx

theorem range_label : ProverX64V3Clmul.Std.RawVecGrowOne3.entryLabel ∈ (((callsIn code 0 code.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup :=
  callee_of_site 3090 (by decide +kernel) (by decide +kernel)

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k c : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {gp q : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List LeanVM.Parameters.E} {more more' L : List (Nat × Nat)}

local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw
local notation "Find'" => AtFind rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

/-- The blocks of the ranges' buffer, among the body's. -/
theorem _root_.ProverAsm.Whir.Open.Built.ranges_nodup (B : Built' σ' own x Te F more m) : (x ++ vecBlock m.dmem (ofr m0 5272) 16).Nodup ∧ ∀ b ∈ vecBlock m.dmem (ofr m0 5272) 16, b ∈ own := by
  have hp := (((ranges_perm m.dmem (ofr m0 5248) Te.patterns.length Te.rings.length).append_right (vecBlock m.dmem (ofr m0 11864) 24)).append_left x)
  have hnd := hp.nodup_iff.mp B.busy_nodup
  rw [ofr_off, List.append_assoc, ← List.append_assoc] at hnd
  refine ⟨(List.nodup_append.mp hnd).1, fun b hb ↦ (B.held (List.mem_append_left _ (mem_termsBlocks.mpr (.inr (.inl ?_))))).1⟩
  rwa [ofr_off]

/-- **The full `Vec` of the ranges grows**, by the call at `y`. `L`: the frame's ranges that the code before the call wrote since the state `m`. -/
theorem ranges_grown {len : Nat} {y : MachineState} {R : MachineState → Prop} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hg : GrowOneAbortFor ProverX64V3Clmul.Std.RawVecGrowOne3.entryLabel 16 8 rt Sr)
    (hSr : Sr + (openFrame + 8) ≤ S) (B : Built' σ' own x Te F more m) (hv : VecOfAt m.dmem (ofr m0 5272) q 16 8 (RangeAt m.dmem) Te.ranges) (c0 : UsizeAt m.dmem (ofr m0 5272) len) (hnp : Te.ranges.length = len) (hlen : len ≤ 2 ^ 51)
    (hc : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own y.data ∧ Same m0 a.ps L own m.dmem y.data.dmem) (hL : clear L 5272 24 = true) (hL' : keepsBut (L ++ [(5272, 5288)]) 24 48 = true)
    (hk : keepsWords (L ++ [(5272, 5288)]) more' = true) (hs : ∀ w ∈ more', w ∈ more) (hpc : y.pc = Kraken.label! ProverX64V3Clmul.Std.RawVecGrowOne3.entryLabel) (hdi : reg y.data .rdi = ofr m0 5272) (hr : Reaches s0 y)
    (cont : ∀ r σ3 own3 q' cap', r.pc = retOf y.data → (∀ g, calleeSaved g = true → reg r.data g = reg y.data g) → Reaches s0 r → Built' σ3 own3 x Te F more' r.data →
      VecOfAt r.data.dmem (ofr m0 5272) q' 16 8 (RangeAt r.data.dmem) Te.ranges → UsizeAt r.data.dmem (ofr m0 5272) cap' → len < cap' → Eventually (step1 Host.exe) R r)
    (stop : ∀ z, StageStop (openStage k calls) s0 z → R z) : Eventually (step1 Host.exe) R y := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨hk1, k2⟩ := hc
  obtain ⟨hnd, hold'⟩ := B.ranges_nodup
  obtain ⟨-, c3, -⟩ := id hv
  have he : Eqs m.dmem y.data.dmem (ofr m0 5272) 24 := Eqs.ofFrame k2.frame hL (by decide)
  have hbe := vecBlock_same he 16
  have hvz : VecOfAt y.data.dmem (ofr m0 5272) q 16 8 (RangeAt y.data.dmem) Te.ranges := vec_keep_plain hv he (k2.held.sub hold') fun _ _ ↦ rangeAt_eqs
  have hold : ∀ b ∈ vecBlock y.data.dmem (ofr m0 5272) 16, b ∈ own := fun b hb ↦ hold' b (hbe ▸ hb)
  have hl2 := slot_lent E.home hk1 (by omega) hSr (o := 5272) (k := 16) (by omega)
  have hoff : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ InRange (ofr m0 5272) 16 q := fun b hb q h1 h2 ↦ hk1.own_stk E.home hb h1 (hl2.2 q h2)
  refine grow_step (v := ofr m0 5272) (p := q) (len := len) (L := [(5272, 5288)]) E.home E.args hg (by decide) (by decide) hSr (by decide) (by decide) hk1 hpc hdi ((he.mono (by decide)).usize c0) ((he.sub (o := 8) (by decide)).usize c3) hlen hold
    (spot_slot (o := 5272) (k := 16) E.home E.args hk1 (by omega) hSr hold (by decide)) hr (fun r σ3 q' hpc2 _ hst hr2 hk2 hfr u0 u1 hal hby ↦ ?_)
    fun u hu ha ↦ stop u (.sub (d := SubSite.place _ ProverX64V3Clmul.Runtime.AllocAbort) (by rw [Target.open_subs]; exact Target.stage_sub range_label) hr hpc ⟨hu, ha⟩)
  have hne : (q', 16 * max (2 * len) 4) ∈ swapped own (vecBlock y.data.dmem (ofr m0 5272) 16) [(q', 16 * max (2 * len) 4)] := mem_swapped.mpr (.inl List.mem_cons_self)
  obtain ⟨-, x3, x4, -, -, -⟩ := own_live hk2 hne
  rw [hbe] at hk2 hfr hst
  have hmp : Mapped y.data.dmem q (16 * Te.ranges.length) := by
    rcases hvz.held with h | ⟨b', hb', rfl, hx⟩
    · exact fun t ht ↦ absurd ht (by rw [h]; exact Nat.not_lt_zero _)
    · exact fun t ht ↦ (own_live hk1 (hold b' hb')).1 t (by omega)
  have h16 : Eqs y.data.dmem r.data.dmem (off (ofr m0 5272) 16) 8 := by
    rw [ofr_off]
    exact Eqs.ofFrame (o := 5288) hst.fr (by decide) (by decide)
  have hvg : VecOfAt r.data.dmem (ofr m0 5272) q' 16 8 (RangeAt r.data.dmem) Te.ranges :=
    vec_grown hvz u0 (by omega) (by omega) u1 h16 x4 hal x3 (by rw [hnp]; exact hby) (fun _ _ hm hx ↦ rangeAt_keep hm hx) hmp
  have hvr : vecBlock r.data.dmem (ofr m0 5272) 16 = [(q', 16 * max (2 * len) 4)] := by
    unfold vecBlock
    rw [usize_word u0, usize_word u1, ofNat_toNat', ite_eq_right (by omega)]
  have hsr : Same m0 a.ps (L ++ [(5272, 5288)]) (own.filter (· ∉ x ++ vecBlock m.dmem (ofr m0 5272) 16)) m.dmem r.data.dmem := by
    refine ⟨k2.frame.trans hst.fr, fun b hb q hq ↦ ?_, fun q hq ↦ (hst.ps q hq).trans (k2.state q hq)⟩
    obtain ⟨y1, y2⟩ := List.mem_filter.mp hb
    exact (hst.own b y1 (fun h ↦ of_decide_eq_true y2 (List.mem_append_right _ h)) q hq (hoff b y1 q hq)).trans (k2.held b y1 q hq)
  have hsw : Swaps own (swapped own (vecBlock m.dmem (ofr m0 5272) 16) [(q', 16 * max (2 * len) 4)]) x x (vecBlock m.dmem (ofr m0 5272) 16) [(q', 16 * max (2 * len) 4)] := by
    have h2 := Swaps.grown (own := own) (x := x) (keep := []) (old := vecBlock m.dmem (ofr m0 5272) 16) (by rwa [List.nil_append])
      (fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ B.mid.held b (List.mem_append_left _ hb)) fun hb ↦ hold' b (by rwa [List.nil_append] at hb)) hfr
    rwa [List.nil_append, List.nil_append] at h2
  exact cont r σ3 _ q' _ hpc2 hst.saved hr2 (B.set_ranges (rs := Te.ranges) hk2 hsr hL' (hvr ▸ hsw) ⟨q', hvg⟩ (hsr.words hk fun w hw ↦ B.mid.more w (hs w hw))) hvg u0 (by omega)

/-- **One more range**: after a walk that writes its place, region 1, and the length. -/
theorem _root_.ProverAsm.Whir.Open.Built.push_range {cap : Nat} {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} {r : Nat × Nat} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (B : Built' σ' own [] Te F more m)
    (hv : VecOfAt m.dmem (ofr m0 5272) q 16 8 (RangeAt m.dmem) Te.ranges) (c0 : UsizeAt m.dmem (ofr m0 5272) cap) (hroom : Te.ranges.length < cap)
    (hK : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(q, 16 * cap)] A g lf m m') (hb : (A.regions g)[1]? = some (off q (16 * Te.ranges.length), 16)) (hsp : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)))
    (hw : writesWithin lf.S [(0, 5296, 5304), (1, 0, 16)] = true) (hlen : UsizeAt m'.dmem (ofr m0 5288) (Te.ranges.length + 1)) (hnew : RangeAt m'.dmem (off q (16 * Te.ranges.length)) r) (hk : keepsWords [(5288, 5296)] more' = true)
    (hs : ∀ w ∈ more', w ∈ more) : Built' σ' own [] { Te with ranges := Te.ranges ++ [r] } F more' m' := by
  obtain ⟨hnd, hold⟩ := B.ranges_nodup
  obtain ⟨-, c3, -, c5, c6, -, c8⟩ := id hv
  have hV : vecBlock m.dmem (ofr m0 5272) 16 = [(q, 16 * cap)] := by
    unfold vecBlock
    rw [usize_word c0, usize_word c3, ofNat_toNat', ite_eq_right (by omega)]
  have hqo : (q, 16 * cap) ∈ own := hold _ (hV ▸ List.mem_cons_self)
  have hlq := own_live B.mid.kept hqo
  simp only at hlq
  have hW : WritesIn A g [(q, 16 * cap)] [(0, 5296, 5304), (1, 0, 16)] := fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl ⟨rfl, by decide⟩
    · obtain rfl := List.mem_singleton.mp hp
      refine .inr ⟨by decide, fun b' n hb' ↦ ?_⟩
      rw [hb] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      refine ⟨by decide, _, List.mem_cons_self, fun q' hq ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := range_ex hq
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)
  obtain ⟨k1, k2, k3⟩ := hK (o := 8) (f' := openFrame) [(0, 5296, 5304), (1, 0, 16)] hsp (Nat.add_comm _ _) hw hW
  have he : Eqs m.dmem m'.dmem (ofr m0 5272) 16 := Eqs.ofFrame k2.frame (by decide) (by decide)
  have c0' := (he.mono (k := 8) (by decide)).usize c0
  have c3' := (he.sub (o := 8) (k := 8) (by decide)).usize c3
  have hvn : VecOfAt m'.dmem (ofr m0 5272) q 16 8 (RangeAt m'.dmem) (Te.ranges ++ [r]) := by
    refine vec_snoc c0' hroom (by omega) c3' (by rw [ofr_off]; exact hlen) c5 c6 (by unfold NoWrap; omega) (fun l hl ↦ rangeAt_eqs (fun t ht ↦ ?_) (c8 l hl)) hnew
    have hin : InRange q (16 * cap) (off q (16 * l) + BitVec.ofNat 64 t) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)
    refine k3 _ (B.mid.kept.own_stk E.home hqo hin) fun p hp h0 b' n hb' hx ↦ ?_
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h0 rfl
    · obtain rfl := List.mem_singleton.mp hp
      rw [hb] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      obtain ⟨u, hu, hy⟩ := range_ex hx
      rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at hy
      have := off_inj hy (by omega) (by omega)
      omega
  have hV2 : vecBlock m'.dmem (ofr m0 5272) 16 = [(q, 16 * cap)] := by
    unfold vecBlock
    rw [usize_word c0', usize_word c3', ofNat_toNat', ite_eq_right (by omega)]
  have hsr : Same m0 a.ps [(5288, 5296)] (own.filter (· ∉ [] ++ vecBlock m.dmem (ofr m0 5272) 16)) m.dmem m'.dmem := by
    refine ⟨k2.frame.mono rfl, k2.held.sub fun b hb ↦ ?_, k2.state⟩
    rw [hV, List.nil_append] at hb
    exact hb
  exact B.set_ranges k1 hsr (by decide +kernel) (by rw [hV2, hV]; exact ⟨fun _ h _ ↦ h, fun b hb ↦ List.mem_singleton.mp hb ▸ hqo, List.nodup_singleton _, fun _ hb ↦ .inl hb⟩) ⟨q, hvn⟩ (hsr.words hk fun w hw ↦ B.mid.more w (hs w hw))

end

#guard_axioms ranges_grown
#guard_axioms Built.push_range

end ProverAsm.Whir.Open.Active
