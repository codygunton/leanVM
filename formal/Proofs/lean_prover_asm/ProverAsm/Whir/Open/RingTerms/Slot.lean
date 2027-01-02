module

public import ProverAsm.Whir.Open.RingTerms.RingModel
public import ProverAsm.Whir.Open.Calls.GrowCopies
import all ProverAsm.Whir.Open.RingTerms.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Target.Calls
import ProverAsm.Heavy

/-!
# The ring in the frame, and room for it (x86-64)

`ring_framed`: from directive 3335 to 3361, the ring's fifteen words are at 640 and the `Vec` of the rings has room (`AtSlot`), or the run ends at a refused allocation. `rings_grown`: the empty `Vec` of the rings gets a buffer.
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverAsm.Whir.Open.Claims (go_reg go_word facs_same eqN vecBlock_one vecBlock_none)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks activeTerms

@[expose] public section

/-- The ring's words in the frame, as the walk has them. -/
def slotSyms : List (Nat × Sym) := [(0, .var 28), (8, .var 29), (16, .var 30), (24, .var 31), (32, .var 32), (40, .var 33), (48, .var 34), (56, .var 18), (64, .var 23), (72, .var 19), (80, .var 20), (88, .var 21), (96, .var 22), (104, .var 25), (112, .var 24)]

/-- The words from 3361 on, but for the ring's. -/
def tailWords (a : OpenArgs) (e : BitVec 64 × Nat) (b tp : BitVec 64) (cap : Nat) : List (Nat × Nat) := (56, cap) :: (152, tp.toNat) :: restWords a e b

/-- The body's other blocks while the ring goes to its place. -/
def partBlocks (a : OpenArgs) (b tp t N hp zp : BitVec 64) (cap hcap : Nat) : List (BitVec 64 × Nat) := pointBlock a zp ++ [(hp, 24 * hcap), (N, 196608), (t, 795648), (tp, 24 * cap), (b, 32 * a.μ)]

/-- **Directive 3361**: the ring is at 640, and the rings' `Vec`, still empty, has room for `rcap` at `q`. -/
structure AtSlot [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (b tp t N hp zp q : BitVec 64) (cap hcap rcap : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own (partBlocks a b tp t N hp zp cap hcap) (activeTerms a) (openClaims a).2.1.toList (tailWords a e b tp cap) m
  slot : ∀ w ∈ ringSlot a t N hp zp hcap, OfrWord m0 (640 + w.1) w.2 m
  room : 1024 ≤ cap ∧ cap < 2 ^ 63
  highs : 2 ^ (openLane a - 10) ≤ hcap ∧ hcap < 2 ^ 63
  few : 24 * a.point.length < 2 ^ 63
  fold : FoldBytes a t N m.dmem
  high : Elems m.dmem hp (highTable a).toList
  point : Elems m.dmem zp a.point
  facs : ∀ l (h : l < (ringFacs a).length), FactorAt m.dmem (off b (32 * l)) (ringFacs a)[l]
  rings : UsizeAt m.dmem (ofr m0 5320) rcap ∧ UsizeAt m.dmem (ofr m0 5328) q.toNat ∧ 0 < rcap ∧ rcap < 2 ^ 63 ∧ q.toNat % 8 = 0
  rbx : reg m .rbx = 0

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k cap hcap : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b tp t N hp zp : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

theorem parts_mem {c : BitVec 64 × Nat} : c ∈ partBlocks a b tp t N hp zp cap hcap ↔ c ∈ pointBlock a zp ∨ c = (hp, 24 * hcap) ∨ c = (N, 196608) ∨ c = (t, 795648) ∨ c = (tp, 24 * cap) ∨ c = (b, 32 * a.μ) := by
  simp only [partBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]

/-- **The ring's parts stay** where their blocks do. -/
theorem parts_keep {d d' : DataMem} {bs : List (BitVec 64 × Nat)} (b1 : 16 ≤ a.μ) (hh : 2 ^ (openLane a - 10) ≤ hcap) (hs : OwnSame bs d d') (hb : ∀ c ∈ partBlocks a b tp t N hp zp cap hcap, c ∈ bs) (h1 : FoldBytes a t N d) (h2 : Elems d hp (highTable a).toList)
    (h3 : Elems d zp a.point) (h4 : ∀ l (h : l < (ringFacs a).length), FactorAt d (off b (32 * l)) (ringFacs a)[l]) :
    FoldBytes a t N d' ∧ Elems d' hp (highTable a).toList ∧ Elems d' zp a.point ∧ ∀ l (h : l < (ringFacs a).length), FactorAt d' (off b (32 * l)) (ringFacs a)[l] :=
  ⟨h1.keep b1 hs (hb _ (parts_mem.mpr (by simp))) (hb _ (parts_mem.mpr (by simp))), h2.keep (c := (hp, 24 * hcap)) hs fun _ ↦ ⟨hb _ (parts_mem.mpr (by simp)), highs_len b1 hh⟩,
    h3.keep (c := (zp, 24 * a.point.length)) hs fun h0 ↦ ⟨hb _ (parts_mem.mpr (.inl (by unfold pointBlock; rw [ite_eq_right h0]; exact List.mem_cons_self))), Nat.le_refl _⟩,
    fun l hl' ↦ facs_same (b := (b, 32 * a.μ)) hs (hb _ (parts_mem.mpr (by simp))) (by rw [ringFacs_length] at hl'; simp only; omega) (h4 l hl')⟩

/-- **The empty `Vec` of the rings gets a buffer**, by the call at `y`. `L`: the frame's ranges that the code before the call wrote since the state `m`. -/
theorem rings_grown {L : List (Nat × Nat)} {y : MachineState} {more' : List (Nat × Nat)} {R : MachineState → Prop} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hg : GrowOneAbortFor ProverX64V3Clmul.Whir.BasisRingGrowOne.entryLabel 120 8 rt Sr)
    (hSr : Sr + (openFrame + 8) ≤ S) (B : Built' σ' own x Te F more m) (h0 : Te.rings = []) (c0 : UsizeAt m.dmem (ofr m0 5320) 0)
    (hc : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own y.data ∧ Same m0 a.ps L own m.dmem y.data.dmem) (hL : clear L 5320 24 = true) (hL' : keepsBut (L ++ [(5320, 5336)]) 72 96 = true)
    (hk : keepsWords (L ++ [(5320, 5336)]) more' = true) (hs : ∀ w ∈ more', w ∈ more) (hpc : y.pc = Kraken.label! ProverX64V3Clmul.Whir.BasisRingGrowOne.entryLabel) (hdi : reg y.data .rdi = ofr m0 5320) (hr : Reaches s0 y)
    (cont : ∀ r σ3 own3 (q : BitVec 64), r.pc = retOf y.data → (∀ g, calleeSaved g = true → reg r.data g = reg y.data g) → Reaches s0 r → Same m0 a.ps [(5320, 5336)] own y.data.dmem r.data.dmem → Built' σ3 own3 x Te F more' r.data →
      UsizeAt r.data.dmem (ofr m0 5320) 4 → UsizeAt r.data.dmem (ofr m0 5328) q.toNat → q.toNat % 8 = 0 → Eventually (step1 Host.exe) R r)
    (stop : ∀ z, StageStop (openStage k calls) s0 z → R z) : Eventually (step1 Host.exe) R y := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨hk1, k2⟩ := hc
  have hxo : ∀ c ∈ x, c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hnx := (List.nodup_append.mp B.busy_nodup).1
  have hl0 : Te.rings.length = 0 := by rw [h0]; rfl
  obtain ⟨p0, hv⟩ := B.terms.2.2.2.1
  rw [ofr_off] at hv
  obtain ⟨-, c3, c4, -⟩ := hv
  rw [hl0] at c4
  have he : Eqs m.dmem y.data.dmem (ofr m0 5320) 24 := Eqs.ofFrame k2.frame hL (by decide)
  have d0 := (he.mono (k := 8) (by decide)).usize c0
  have hV : vecBlock y.data.dmem (ofr m0 5320) 120 = [] := vecBlock_none d0
  have hold : ∀ c ∈ vecBlock y.data.dmem (ofr m0 5320) 120, c ∈ own := fun c hc ↦ by rw [hV] at hc; cases hc
  have hl2 := slot_lent E.home hk1 (by omega) hSr (o := 5320) (k := 16) (by omega)
  have hoff : ∀ c ∈ own, ∀ q, InRange c.1 c.2 q → ¬ InRange (ofr m0 5320) 16 q := fun c hc q h1 h2 ↦ hk1.own_stk E.home hc h1 (hl2.2 q h2)
  refine grow_step (v := ofr m0 5320) (p := p0) (len := 0) (L := [(5320, 5336)]) E.home E.args hg (by decide) (by decide) hSr (by decide) (by decide) hk1 hpc hdi
    d0 ((he.sub (o := 8) (by decide)).usize c3) (by decide) hold (spot_slot (o := 5320) (k := 16) E.home E.args hk1 (by omega) hSr hold (by decide)) hr (fun r σ3 q' hpc2 _ hst hr2 hk2 hfr u0 u1 hal _ ↦ ?_)
    fun u hu ha ↦ stop u (.sub (d := SubSite.place _ ProverX64V3Clmul.Runtime.AllocAbort) (by rw [Target.open_subs]; exact Target.stage_sub Claims.ring_label) hr hpc ⟨hu, ha⟩)
  have hne : (q', 120 * 4) ∈ swapped own (vecBlock y.data.dmem (ofr m0 5320) 120) [(q', 120 * 4)] := mem_swapped.mpr (.inl List.mem_cons_self)
  obtain ⟨-, x3, x4, x5, -, -⟩ := own_live hk2 hne
  rw [hV] at hk2 hfr hst
  have s2 : Same m0 a.ps [(5320, 5336)] own y.data.dmem r.data.dmem := ⟨hst.fr, fun c hc q hq ↦ hst.own c hc List.not_mem_nil q hq (hoff c hc q hq), hst.ps⟩
  have hsr := k2.trans s2 fun _ h ↦ h
  have h16 : UsizeAt r.data.dmem (off (ofr m0 5320) 16) 0 := (show Eqs y.data.dmem r.data.dmem (off (ofr m0 5320) 16) 8 by
    rw [ofr_off]
    exact Eqs.ofFrame (o := 5336) hst.fr (by decide) (by decide)).usize ((he.sub (o := 16) (by decide)).usize c4)
  have hvr : vecBlock r.data.dmem (ofr m0 5320) 120 = [(q', 120 * 4)] := vecBlock_one u0 u1 (by decide)
  have hnm : (q', 120 * 4) ∉ own := hfr.resolve_right List.not_mem_nil
  have B2 := B.set_rings (old := []) (new := [(q', 120 * 4)]) (Q := []) (rs := []) (x' := x) (more' := more') hk2 ⟨hsr.frame, hsr.held.sub fun c hc ↦ (List.mem_filter.mp hc).1, hsr.state⟩ hL'
    ⟨fun c hc _ ↦ mem_swapped.mpr (.inr ⟨hc, List.not_mem_nil⟩), fun c hc ↦ (List.mem_append.mp hc).elim (fun hc ↦ mem_swapped.mpr (.inr ⟨hxo c hc, List.not_mem_nil⟩)) fun hc ↦ mem_swapped.mpr (.inl hc),
      List.nodup_append.mpr ⟨hnx, List.nodup_singleton _, fun c hc c' hc' he ↦ hnm (by rw [← List.mem_singleton.mp hc', ← he]; exact hxo c hc)⟩, fun c hc ↦ (List.mem_append.mp hc).elim (fun hc ↦ .inl (List.mem_append_left _ hc)) fun hc ↦ .inr (by rw [List.mem_singleton.mp hc]; exact hnm)⟩
    (by rw [hl0]; unfold ringsBlocks; rw [vecBlock_none c0]; exact .refl _) (by unfold ringsBlocks; rw [hvr]; exact .refl _)
    ⟨q', ⟨_, u0, Nat.zero_le _, by decide⟩, u1, h16, x4, hal, by show NoWrap q' 0; unfold NoWrap; omega, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩ (hsr.words hk fun w hw ↦ B.mid.more w (hs w hw))
  have e : { Te with rings := [] } = Te := by rw [← h0]
  rw [e] at B2
  exact cont r σ3 _ q' hpc2 hst.saved hr2 s2 B2 u0 (by rw [← ofr_off m0 5320 8]; exact u1) hal

/-- **The ring in the frame, and room in the `Vec` of the rings**, from directive 3335 to 3361. -/
theorem ring_framed (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hg : GrowOneAbortFor ProverX64V3Clmul.Whir.BasisRingGrowOne.entryLabel 120 8 rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : AtParts rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own b tp t N hp zp cap hcap st.data) (hpc : st.pc = Host.addrOf (k + 3335)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3361) ∧ ∃ σ2 own2 q rcap, AtSlot rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 b tp t N hp zp q cap hcap rcap z.data)) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have hl6 : openLane a = a.μ - 6 := rfl
  have hp2 : 2 ^ (openLane a - 10) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
  have B : Built' σ' own (partBlocks a b tp t N hp zp cap hcap) (activeTerms a) (openClaims a).2.1.toList (partWords a e b tp t N hp cap) st.data := h.built
  have hfew := h.few
  have hhi := h.highs
  have hxo : ∀ c ∈ partBlocks a b tp t N hp zp cap hcap, c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hr0 : (activeTerms a).rings = [] := by unfold activeTerms; rfl
  obtain ⟨q, hv⟩ := B.terms.2.2.2.1
  rw [ofr_off, hr0] at hv
  obtain ⟨⟨rcap, c0, -, c2⟩, c3, c4, -, c6, -⟩ := hv
  rw [ofr_off] at c3 c4
  have W := fun {o v : Nat} (i : Nat) (h : (partWords a e b tp t N hp cap)[i]? = some (o, v)) ↦ B.word (o := o) (v := v) (List.mem_of_getElem? h)
  have hx := (W (o := 144) (v := ringBlock a.μ a.layout % 2 ^ openLane a) 12 rfl).lt
  have hn := (B.late (o := 18064) (v := a.rest.length) (by simp [openLate])).lt
  let g := ghosts m0 openFrame [BitVec.ofNat 64 hcap, BitVec.ofNat 64 (2 ^ (openLane a - 10)), BitVec.ofNat 64 a.point.length, zp, BitVec.ofNat 64 a.point.length, hp, BitVec.ofNat 64 a.rest.length, BitVec.ofNat 64 (ringBlock a.μ a.layout % 2 ^ openLane a), BitVec.ofNat 64 0, BitVec.ofNat 64 rcap,
    BitVec.ofNat 64 128, t, BitVec.ofNat 64 128, BitVec.ofNat 64 3072, N, BitVec.ofNat 64 3072, BitVec.ofNat 64 128]
  have hrs : rJ.regions g = frameReg m0 openFrame 16 :: [] := rfl
  have hcmp : CmpOp.eq.apply .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 rcap) = decide (0 = rcap) := eqN (by decide) (by omega)
  have slots : ∀ (z : MachineState) cs S stp, (⟨cs, S, stp⟩ : Leaf).Holds (rJ.envAt k g st.data) k z → (slotSyms.all fun p ↦ hasWord rJ S 0 (640 + p.1 + 8) p.2) = true → ∀ w ∈ ringSlot a t N hp zp hcap, OfrWord m0 (640 + w.1) w.2 z.data := fun z cs S stp hl ha ↦ by
    have f : ∀ (i : Nat) (o : Nat) (v : Sym) (n : Nat), slotSyms[i]? = some (o, v) → (v.eval (rJ.envAt k g st.data)).toNat = n → OfrWord m0 (640 + o) n z.data := fun i o v n hm hx ↦ go_word hrs hl (640 + o) v (List.all_eq_true.mp ha _ (List.mem_of_getElem? hm)) hx
    have hA : AllOf (fun w : Nat × Nat ↦ OfrWord m0 (640 + w.1) w.2 z.data) (ringSlot a t N hp zp hcap) := ⟨f 0 _ _ _ rfl rfl, f 1 _ _ _ rfl rfl, f 2 _ _ _ rfl rfl, f 3 _ _ _ rfl rfl, f 4 _ _ _ rfl rfl, f 5 _ _ _ rfl rfl, f 6 _ _ _ rfl rfl, f 7 _ _ _ rfl (natW (by omega)),
      f 8 _ _ _ rfl rfl, f 9 _ _ _ rfl (natW (by omega)), f 10 _ _ _ rfl (natW (by omega)), f 11 _ _ _ rfl rfl, f 12 _ _ _ rfl (natW (by omega)), f 13 _ _ _ rfl (natW hx), f 14 _ _ _ rfl (natW hn), trivial⟩
    exact fun w hw ↦ mem_of_allOf hA hw
  have hsub : ∀ w ∈ tailWords a e b tp cap, w ∈ partWords a e b tp t N hp cap := fun w hw ↦ by
    simp only [tailWords, partWords, List.mem_cons, List.mem_append] at hw ⊢
    tauto
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) yJ hrs trivial .nil hpc rfl ⟨h.rbx, h.r12, h.rdx, h.rdi, h.rbp, trivial⟩
    ⟨word_in (n := 16) (W (o := 80) (v := 0) 14 rfl) rfl, word_in (n := 16) (B.late (o := 18064) (v := a.rest.length) (by simp [openLate])) (natW hn), word_in (n := 16) (W (o := 88) (v := hp.toNat) 0 rfl) rfl,
      word_in (n := 16) (W (o := 144) (v := ringBlock a.μ a.layout % 2 ^ openLane a) 12 rfl) (natW hx), word_in (n := 16) (o := 5336) (wordAt_of_usizeAt c4) rfl, word_in (n := 16) (o := 5320) (wordAt_of_usizeAt c0) (natW (by omega)),
      word_in (n := 16) (W (o := 10280) (v := 128) 3 rfl) rfl, word_in (n := 16) (W (o := 10288) (v := t.toNat) 4 rfl) rfl, word_in (n := 16) (W (o := 10296) (v := 128) 5 rfl) rfl, word_in (n := 16) (W (o := 10304) (v := 3072) 6 rfl) rfl,
      word_in (n := 16) (W (o := 10312) (v := N.toNat) 7 rfl) rfl, word_in (n := 16) (W (o := 10320) (v := 3072) 8 rfl) rfl, word_in (n := 16) (W (o := 10328) (v := 128) 9 rfl) rfl, trivial⟩
    trivial trivial trivial trivial ⟨trivial, rfl, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, fun c hl hz hK ↦ ?_, trivial⟩
  · have h1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 rcap)) = true := hl.2.1.1
    rw [hcmp] at h1
    have h1 := of_decide_eq_false ((Bool.not_eq_true' _).mp h1)
    have hw : writesWithin yJ.S0 [(0, 648, 768), (0, 184, 192)] = true := by decide +kernel
    obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [(0, 648, 768), (0, 184, 192)] (by decide +kernel) (Nat.add_comm _ _) hw (frame_writes (by decide +kernel))
    have B2 := B.leaf (more' := tailWords a e b tp cap) hK (fun _ hb ↦ (nomatch hb)) [(0, 648, 768), (0, 184, 192)] (by decide +kernel) hw (frame_writes (by decide +kernel)) (by decide +kernel) rfl hsub
    have he : Eqs st.data.dmem z.data.dmem (ofr m0 5320) 24 := Eqs.ofFrame k2.frame (by decide +kernel) (by decide)
    obtain ⟨p1, p2, p3, p4⟩ := parts_keep b1 hhi.1 (k2.held.sub fun c hc ↦ List.mem_filter.mpr ⟨hc, rfl⟩) hxo h.fold h.high h.point h.facs
    have e8 := (he.sub (o := 8) (k := 8) (by decide))
    rw [ofr_off] at e8
    exact .done _ (.inr ⟨hz, hl.2.2, σ', own, q, rcap, ⟨B2, slots z _ _ _ hl (by decide +kernel), h.room, hhi, hfew, p1, p2, p3, p4, ⟨(he.mono (by decide)).usize c0, e8.usize c3, by omega, c2, c6⟩, go_reg hl .rbx (.var 26) (by decide +kernel) rfl⟩⟩)
  have h1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 rcap)) = false := hl.2.1.1
  rw [hcmp] at h1
  have h1 : 0 = rcap := of_decide_eq_true (by simpa using h1)
  subst h1
  have hc := leaf_call hK [(0, 0, 8), (0, 648, 768), (0, 184, 192)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine rings_grown (calls := calls) (more' := tailWords a e b tp cap) E hg hSr B hr0 c0 hc (by decide +kernel) (by decide +kernel) rfl hsub hl.2.2.1 (go_reg hl .rdi (.ptr 0 5328) (by decide +kernel) (Blocks.ofr_ptr 5320)) hz
    (fun r σ3 own3 q' hpc2 hsv hr2 s2 B2 u0 u1 hal ↦ ?_) fun z hz ↦ .inl hz
  have ws := slots c _ _ _ hl (by decide +kernel)
  obtain ⟨p1, p2, p3, p4⟩ := parts_keep b1 hhi.1 (hc.2.held.trans s2.held) hxo h.fold h.high h.point h.facs
  refine .done _ (.inr ⟨hr2, hpc2.trans hl.2.2.2, σ3, own3, q', 4, ⟨B2, fun w hw ↦ s2.word ?_ ?_ (ws w hw), h.room, hhi, hfew, p1, p2, p3, p4, ⟨u0, u1, by decide, by decide, hal⟩, (hsv .rbx rfl).trans (go_reg hl .rbx (.var 26) (by decide +kernel) rfl)⟩⟩)
  all_goals
    simp only [ringSlot, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> decide

end

#guard_axioms rings_grown
#guard_axioms ring_framed

end ProverAsm.Whir.Open.RingTerms
