module

public import ProverAsm.Whir.Open.Claims.NewPattern
import all ProverAsm.Whir.Open.Claims.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Ring.Pre
import ProverAsm.Whir.Open.Target.Calls
import ProverAsm.Heavy

/-!
# A new pattern goes to its place (x86-64)

`pattern_framed`: from directive 2936 to 2961, the pattern is in the frame, and the `Vec` of the patterns has room. `pattern_placed`: to 2575, the pattern is the last of them.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks table

@[expose] public section

/-- The words of the pattern in the frame, as the walk has them, and their values. -/
def slotSyms : List (Nat × Sym) := [(640, .var 22), (648, .var 20), (656, .var 22), (664, .lit 1), (672, .ptr 1 0), (680, .lit 1), (688, .var 24), (696, .var 25), (704, .var 26), (712, .var 27), (720, .var 28), (728, .var 29), (736, .lit 0), (744, .lit 1), (752, .lit 0)]
def slotHead (cb fb p1 p2 : BitVec 64) : List (Nat × Nat) := [(640, 10), (648, fb.toNat), (656, 10), (664, 1), (672, cb.toNat), (680, 1), (688, 128), (696, p2.toNat), (704, 128), (712, 128), (720, p1.toNat), (728, 128), (736, 0), (744, 1), (752, 0)]

/-- The body's other blocks while the new pattern goes to its place: the claim's, the factors', the two packed forms', and the one of the claim's own factors. -/
def newBlocks (a : OpenArgs) (cb fb p1 p2 b : BitVec 64) : List (BitVec 64 × Nat) := [(cb, 8), (fb, 320), (p2, 24576), (p1, 24576), (b, 32 * a.μ)]

/-- The blocks of the elements of a `Vec` of patterns. -/
def elemBlocks (d : DataMem) (v : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) := (List.range n).flatMap fun i ↦ patternBlocks d (elemAt d v i)

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k i pcap : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x x' : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b fb cb p1 p2 q : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

local notation "New'" => AtNew rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw i b
local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

theorem _root_.ProverAsm.Whir.Open.Built.adds (h : Built' σ' own x Te F more m) {l : List (Nat × Nat)} (hw : ∀ w ∈ l, OfrWord m0 w.1 w.2 m) : Built' σ' own x Te F (l ++ more) m :=
  ⟨{ h.mid with more := fun w hx ↦ (List.mem_append.mp hx).elim (hw w) (h.mid.more w) }, h.terms, h.lanes⟩

theorem _root_.ProverAsm.Whir.Open.Built.pats_nodup (B : Built' σ' own x Te F more m) : (x ++ patternsBlocks m.dmem (ofr m0 5296) Te.patterns.length).Nodup := by
  have hnd := (((patterns_perm m.dmem (ofr m0 5248) _ Te.rings.length).append_right (vecBlock m.dmem (ofr m0 11864) 24)).append_left x).nodup_iff.mp B.busy_nodup
  rw [ofr_off, List.append_assoc, ← List.append_assoc] at hnd
  exact (List.nodup_append.mp hnd).1

/-- The blocks of elements that moved, or stayed, with their blocks. -/
theorem elemBlocks_moved {d d' : DataMem} {v p p' : BitVec 64} {ps ps' : List Pattern} {n : Nat} (h : VecOfAt d v p 120 8 (PatternAt d) ps) (h' : VecOfAt d' v p' 120 8 (PatternAt d') ps')
    (hm : ∀ l < n, Moves d d' (off p (120 * l)) (off p' (120 * l)) 120) : elemBlocks d' v n = elemBlocks d v n := List.flatMap_congr fun l hl ↦ by
  rw [h.base l rfl, h'.base l rfl, patternBlocks_same (hm l (List.mem_range.mp hl))]

theorem ring_label : ProverX64V3Clmul.Whir.BasisRingGrowOne.entryLabel ∈ (((callsIn code 0 code.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup :=
  callee_of_site 2960 (by decide +kernel) (by decide +kernel)

/-- The blocks of the patterns are their buffer's and their elements'. -/
theorem patternsBlocks_eq (d : DataMem) (v : BitVec 64) (n : Nat) : patternsBlocks d v n = vecBlock d v 120 ++ elemBlocks d v n := rfl

/-- **The full `Vec` of the patterns grows**, by the call at `y`. `L`, `W`: the frame's ranges and the blocks of `x` that the code before the call wrote since the state `m`. -/
theorem patterns_grown {len : Nat} {L : List (Nat × Nat)} {W' : List (BitVec 64 × Nat)} {y : MachineState} {more' : List (Nat × Nat)} {R : MachineState → Prop} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k)
    (hg : GrowOneAbortFor ProverX64V3Clmul.Whir.BasisRingGrowOne.entryLabel 120 8 rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (B : Built' σ' own x Te F more m) (hv : VecOfAt m.dmem (ofr m0 5296) q 120 8 (PatternAt m.dmem) Te.patterns)
    (c0 : UsizeAt m.dmem (ofr m0 5296) len) (hnp : Te.patterns.length = len) (hlen : len ≤ 2 ^ 51) (hWx : ∀ b ∈ W', b ∈ x) (hk1 : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own y.data)
    (k2 : Same m0 a.ps L (own.filter (· ∉ W')) m.dmem y.data.dmem) (hL : clear L 5296 24 = true) (hL' : keepsBut (L ++ [(5296, 5312)]) 48 72 = true) (hk : keepsWords (L ++ [(5296, 5312)]) more' = true) (hs : ∀ w ∈ more', w ∈ more)
    (hpc : y.pc = Kraken.label! ProverX64V3Clmul.Whir.BasisRingGrowOne.entryLabel) (hdi : reg y.data .rdi = ofr m0 5296) (hr : Reaches s0 y)
    (cont : ∀ r σ3 own3 q' cap', r.pc = retOf y.data → (∀ g, calleeSaved g = true → reg r.data g = reg y.data g) → Reaches s0 r → Same m0 a.ps [(5296, 5312)] x y.data.dmem r.data.dmem → Built' σ3 own3 x Te F more' r.data →
      VecOfAt r.data.dmem (ofr m0 5296) q' 120 8 (PatternAt r.data.dmem) Te.patterns → UsizeAt r.data.dmem (ofr m0 5296) cap' → len < cap' → Eventually (step1 Host.exe) R r)
    (stop : ∀ z, StageStop (openStage k calls) s0 z → R z) : Eventually (step1 Host.exe) R y := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have hxo : ∀ c ∈ x, c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hpats := B.pats
  have hpc' : ∀ c ∈ patternsBlocks m.dmem (ofr m0 5296) Te.patterns.length, c ∈ own.filter (· ∉ W') := fun c hc ↦ List.mem_filter.mpr ⟨(hpats c hc).1, decide_eq_true fun h ↦ (hpats c hc).2 (hWx c h)⟩
  obtain ⟨-, c3, -⟩ := id hv
  have he : Eqs m.dmem y.data.dmem (ofr m0 5296) 24 := Eqs.ofFrame k2.frame hL (by decide)
  have hbe := vecBlock_same he 120
  obtain ⟨hvz, hbz⟩ := patterns_keep hv he (k2.held.sub hpc')
  rw [patternsBlocks_eq, patternsBlocks_eq, hbe] at hbz
  have hbz := List.append_cancel_left hbz
  have hnd : (x ++ (vecBlock m.dmem (ofr m0 5296) 120 ++ elemBlocks m.dmem (ofr m0 5296) Te.patterns.length)).Nodup := B.pats_nodup
  have hnv := List.nodup_append.mp (List.nodup_append.mp hnd).2.1
  have hold' : ∀ c ∈ vecBlock m.dmem (ofr m0 5296) 120, c ∈ own := fun c hc ↦ (hpats c (List.mem_append_left _ hc)).1
  have hold : ∀ c ∈ vecBlock y.data.dmem (ofr m0 5296) 120, c ∈ own := fun c hc ↦ hold' c (hbe ▸ hc)
  have hl2 := slot_lent E.home hk1 (by omega) hSr (o := 5296) (k := 16) (by omega)
  have hoff : ∀ c ∈ own, ∀ q, InRange c.1 c.2 q → ¬ InRange (ofr m0 5296) 16 q := fun c hc q h1 h2 ↦ hk1.own_stk E.home hc h1 (hl2.2 q h2)
  refine grow_step (v := ofr m0 5296) (p := q) (len := len) (L := [(5296, 5312)]) E.home E.args hg (by decide) (by decide) hSr (by decide) (by decide) hk1 hpc hdi
    ((he.mono (by decide)).usize c0) ((he.sub (o := 8) (by decide)).usize c3) (by omega) hold (spot_slot (o := 5296) (k := 16) E.home E.args hk1 (by omega) hSr hold (by decide)) hr (fun r σ3 q' hpc2 _ hst hr2 hk2 hfr u0 u1 hal hby ↦ ?_)
    fun u hu ha ↦ stop u (.sub (d := SubSite.place _ ProverX64V3Clmul.Runtime.AllocAbort) (by rw [Target.open_subs]; exact Target.stage_sub ring_label) hr hpc ⟨hu, ha⟩)
  have hne : (q', 120 * max (2 * len) 4) ∈ swapped own (vecBlock y.data.dmem (ofr m0 5296) 120) [(q', 120 * max (2 * len) 4)] := mem_swapped.mpr (.inl List.mem_cons_self)
  obtain ⟨-, x3, x4, x5, -, -⟩ := own_live hk2 hne
  rw [hbe] at hk2 hfr hst
  have hzr : ∀ c ∈ own, c ∉ vecBlock m.dmem (ofr m0 5296) 120 → ∀ q, InRange c.1 c.2 q → r.data.dmem.get? q = y.data.dmem.get? q := fun c hc hx q hq ↦ hst.own c hc hx q hq (hoff c hc q hq)
  have hmp : Mapped y.data.dmem q (120 * Te.patterns.length) := by
    rcases hvz.held with h | ⟨b', hb', rfl, hx⟩
    · exact fun t ht ↦ absurd ht (by rw [h]; exact Nat.not_lt_zero _)
    · exact fun t ht ↦ (own_live hk1 (hold b' hb')).1 t (by omega)
  have helem : ∀ l < Te.patterns.length, OwnSame (patternBlocks y.data.dmem (off q (120 * l))) y.data.dmem r.data.dmem := fun l hl' c hc ↦ by
    have h2 : c ∈ elemBlocks m.dmem (ofr m0 5296) Te.patterns.length := by
      rw [← hbz]
      exact List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl', by rwa [hvz.base l rfl]⟩
    exact hzr c (hpats c (List.mem_append_right _ h2)).1 fun hx ↦ hnv.2.2 c hx c h2 rfl
  have h16 : Eqs y.data.dmem r.data.dmem (off (ofr m0 5296) 16) 8 := by
    rw [ofr_off]
    exact Eqs.ofFrame (o := 5312) hst.fr (by decide) (by decide)
  have hmv : ∀ l < Te.patterns.length, Moves y.data.dmem r.data.dmem (off q (120 * l)) (off q' (120 * l)) 120 := fun l hl' t ht ↦ by
    have hlt : 120 * l + t < 120 * len := by omega
    have := hby (120 * l + t) (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; exact hlt)
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at this
    rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, this]
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hmp (120 * l + t) (by rw [hnp]; exact hlt))
    rw [hu]
    rfl
  have hvg : VecOfAt r.data.dmem (ofr m0 5296) q' 120 8 (PatternAt r.data.dmem) Te.patterns :=
    vec_grown hvz u0 (by omega) (by omega) u1 h16 x4 hal x3 (by rw [hnp]; exact hby) (fun l hl' hm hx ↦ hx.keep hm (helem l hl')) hmp
  have hvr : vecBlock r.data.dmem (ofr m0 5296) 120 = [(q', 120 * max (2 * len) 4)] := by
    unfold vecBlock
    rw [usize_word u0, usize_word u1, ofNat_toNat', ite_eq_right (by omega)]
  have hsr : Same m0 a.ps (L ++ [(5296, 5312)]) (own.filter (· ∉ x ++ vecBlock m.dmem (ofr m0 5296) 120)) m.dmem r.data.dmem := by
    refine ⟨k2.frame.trans hst.fr, fun c hc q hq ↦ ?_, fun q hq ↦ (hst.ps q hq).trans (k2.state q hq)⟩
    obtain ⟨y1, y2⟩ := List.mem_filter.mp hc
    have y2 := of_decide_eq_true y2
    exact (hzr c y1 (fun h ↦ y2 (List.mem_append_right _ h)) q hq).trans (k2.held c (List.mem_filter.mpr ⟨y1, decide_eq_true fun e ↦ y2 (List.mem_append_left _ (hWx c e))⟩) q hq)
  have hsw : Swaps own (swapped own (vecBlock m.dmem (ofr m0 5296) 120) [(q', 120 * max (2 * len) 4)]) x x (vecBlock m.dmem (ofr m0 5296) 120) [(q', 120 * max (2 * len) 4)] := by
    have h1 : (x ++ ([] ++ vecBlock m.dmem (ofr m0 5296) 120)).Nodup := by
      rw [← List.append_assoc] at hnd
      rw [List.nil_append]
      exact (List.nodup_append.mp hnd).1
    have h2 := Swaps.grown h1 (fun c hc ↦ (List.mem_append.mp hc).elim (hxo c) fun hc ↦ hold' c (by rwa [List.nil_append] at hc)) hfr
    rwa [List.nil_append, List.nil_append] at h2
  have B2 := B.set_patterns (old := vecBlock m.dmem (ofr m0 5296) 120) (new := [(q', 120 * max (2 * len) 4)]) (Q := elemBlocks m.dmem (ofr m0 5296) Te.patterns.length) (ps := Te.patterns) (x' := x)
    (more' := more') hk2 hsr hL' hsw (.refl _)
    (by
      show (vecBlock r.data.dmem (ofr m0 5296) 120 ++ elemBlocks r.data.dmem (ofr m0 5296) Te.patterns.length).Perm _
      rw [hvr, elemBlocks_moved hvz hvg hmv, hbz])
    ⟨q', hvg⟩ (hsr.words hk fun w hw ↦ B.mid.more w (hs w hw))
  have hzx : OwnSame x y.data.dmem r.data.dmem := fun c hc ↦ hzr c (hxo c hc) fun hx ↦ (List.nodup_append.mp hnd).2.2 c hc c (List.mem_append_left _ hx) rfl
  exact cont r σ3 _ q' _ hpc2 hst.saved hr2 ⟨hst.fr, hzx, hst.ps⟩ B2 hvg u0 (by omega)

/-- **The pattern in the frame, and room in the `Vec` of the patterns**, from directive 2936 to 2961. -/
theorem pattern_framed (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hg : GrowOneAbortFor ProverX64V3Clmul.Whir.BasisRingGrowOne.entryLabel 120 8 rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    (hi : i < a.rest.length) (h : New' σ' own (newBlocks a cb fb p1 p2 b) (formWords a pw i p1 p2) st.data) (hp : Parts a i fb p1 p2 st.data.dmem) (rax : reg st.data .rax = cb) (r12 : reg st.data .r12 = fb) (r15 : reg st.data .r15 = a.stackVec)
    (hpc : st.pc = Host.addrOf (k + 2936)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2961) ∧ ∃ σ2 own2 q pcap,
      New' σ2 own2 (newBlocks a cb fb p1 p2 b) (slotHead cb fb p1 p2 ++ claimWords a pw i) z.data ∧ Parts a i fb p1 p2 z.data.dmem ∧ UsizeAt z.data.dmem cb i ∧ VecOfAt z.data.dmem (ofr m0 5296) q 120 8 (PatternAt z.data.dmem) (pats a i) ∧
      UsizeAt z.data.dmem (ofr m0 5296) pcap ∧ (pats a i).length < pcap ∧ reg z.data .r14 = BitVec.ofNat 64 (pats a i).length ∧ reg z.data .r15 = a.stackVec)) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have hm : maxStackedClaims = 512 := rfl
  have b1 := (Blocks.stack_facts E.pre).1
  have hcount : (pats a i).length ≤ i := (after_sizes (a := a) b1 (Nat.le_of_lt hi)).count
  have B := h.built
  have hxo : ∀ c ∈ newBlocks a cb fb p1 p2 b, c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hco : (cb, 8) ∈ own := hxo _ (by simp [newBlocks])
  have hfo : (fb, 320) ∈ own := hxo _ (by simp [newBlocks])
  have h1o : (p1, 24576) ∈ own := hxo _ (by simp [newBlocks])
  have h2o : (p2, 24576) ∈ own := hxo _ (by simp [newBlocks])
  have hbo : (b, 32 * a.μ) ∈ own := hxo _ h.mem
  obtain ⟨q, hv⟩ := B.terms.2.2.1
  rw [ofr_off] at hv
  have hv : VecOfAt st.data.dmem (ofr m0 5296) q 120 8 (PatternAt st.data.dmem) (pats a i) := hv
  obtain ⟨⟨pcap, c0, c1, c2⟩, c3, c4, -⟩ := id hv
  have hpats : ∀ c ∈ patternsBlocks st.data.dmem (ofr m0 5296) (pats a i).length, c ∈ own ∧ c ∉ newBlocks a cb fb p1 p2 b := B.pats
  have w1 := wordAt_of_usizeAt c0
  have w2 := wordAt_of_usizeAt c4
  rw [ofr_off] at w2
  generalize hnp : (pats a i).length = np at hcount c1 c4 w2
  have hs := clr_own E (kept_clr E.home (by omega) B.mid.kept) hco (o := 0) (n := 8) (Nat.le_refl 8) (by decide)
  rw [off_zero] at hs
  have hcb := (own_live B.mid.kept hco).2.2.1
  have W := fun {o v : Nat} (h : (o, v) ∈ formWords a pw i p1 p2) ↦ B.word h
  let g := ghosts m0 openFrame [cb, b, fb, a.stackVec, BitVec.ofNat 64 10, BitVec.ofNat 64 i, BitVec.ofNat 64 128, p2, BitVec.ofNat 64 128, BitVec.ofNat 64 128, p1, BitVec.ofNat 64 128, BitVec.ofNat 64 np, BitVec.ofNat 64 pcap]
  have hrs : tCC.regions g = frameReg m0 openFrame 16 :: [(cb, 8)] := rfl
  have hcmp : CmpOp.eq.apply .W64 (BitVec.ofNat 64 np) (BitVec.ofNat 64 pcap) = decide (np = pcap) := eqN (by omega) (by omega)
  have hW : WritesIn tCC g [(cb, 8)] [(0, 0, 8), (0, 648, 768), (1, 0, 8)] := fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inl ⟨rfl, by decide⟩
    · refine .inr ⟨by decide, fun b' n hb' ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact ⟨by decide, _, List.mem_cons_self, fun q hq ↦ hq⟩
  have slots : ∀ (z : MachineState) cs S stp, (⟨cs, S, stp⟩ : Leaf).Holds (tCC.envAt k g st.data) k z → (slotSyms.all fun p ↦ hasWord tCC S 0 (p.1 + 8) p.2) = true → ∀ w ∈ slotHead cb fb p1 p2, OfrWord m0 w.1 w.2 z.data := fun z cs S stp hl ha ↦ by
    have f : ∀ (o : Nat) (v : Sym) (n : Nat), (o, v) ∈ slotSyms → (v.eval (tCC.envAt k g st.data)).toNat = n → OfrWord m0 o n z.data := fun o v n hm hx ↦ go_word hrs hl o v (List.all_eq_true.mp ha _ hm) hx
    have hA : AllOf (fun w : Nat × Nat ↦ OfrWord m0 w.1 w.2 z.data) (slotHead cb fb p1 p2) := ⟨f 640 (.var 22) _ (by simp [slotSyms]) rfl, f 648 (.var 20) _ (by simp [slotSyms]) rfl, f 656 (.var 22) _ (by simp [slotSyms]) rfl, f 664 (.lit 1) _ (by simp [slotSyms]) rfl, f 672 (.ptr 1 0) _ (by simp [slotSyms]) (congrArg BitVec.toNat (int0 _)), f 680 (.lit 1) _ (by simp [slotSyms]) rfl, f 688 (.var 24) _ (by simp [slotSyms]) rfl, f 696 (.var 25) _ (by simp [slotSyms]) rfl, f 704 (.var 26) _ (by simp [slotSyms]) rfl, f 712 (.var 27) _ (by simp [slotSyms]) rfl, f 720 (.var 28) _ (by simp [slotSyms]) rfl, f 728 (.var 29) _ (by simp [slotSyms]) rfl, f 736 (.lit 0) _ (by simp [slotSyms]) rfl, f 744 (.lit 1) _ (by simp [slotSyms]) rfl, f 752 (.lit 0) _ (by simp [slotSyms]) rfl, trivial⟩
    exact fun w hw ↦ mem_of_allOf hA hw
  have hnc : ∀ c ∈ own, c ≠ (cb, 8) → c ∈ own.filter (· ∉ [(cb, 8)]) := fun c hc hx ↦ List.mem_filter.mpr ⟨hc, decide_eq_true fun h ↦ hx (List.mem_singleton.mp h)⟩
  have hfc : (fb, 320) ≠ (cb, 8) := by simp
  have h1c : (p1, 24576) ≠ (cb, 8) := by simp
  have h2c : (p2, 24576) ≠ (cb, 8) := by simp
  have hbc : (b, 32 * a.μ) ≠ (cb, 8) := fun e ↦ by have := (Prod.mk.inj e).2; omega
  have hpc' : ∀ c ∈ patternsBlocks st.data.dmem (ofr m0 5296) (pats a i).length, c ∈ own.filter (· ∉ [(cb, 8)]) := fun c hc ↦ hnc c (hpats c hc).1 fun e ↦ (hpats c hc).2 (e ▸ by simp [newBlocks])
  refine built_go E B [(cb, 8)] (fun c hc ↦ List.mem_singleton.mp hc ▸ hco) wCC hrs ⟨hs, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨rax.trans (int0 _).symm, h.rbx, r12, r15, trivial⟩
    ⟨word_in (n := 16) (W (o := 96) (v := 10) (by simp [formWords, claimWords, loopWords, varWords, show lowVarsMax = 10 from rfl])) rfl, word_in (n := 16) (W (o := 32) (v := i) (by simp [formWords, claimWords])) (natW (by omega)),
      word_in (n := 16) (W (o := 10280) (v := 128) (by simp [formWords])) rfl, word_in (n := 16) (W (o := 10288) (v := p2.toNat) (by simp [formWords])) rfl, word_in (n := 16) (W (o := 10296) (v := 128) (by simp [formWords])) rfl,
      word_in (n := 16) (W (o := 10304) (v := 128) (by simp [formWords])) rfl, word_in (n := 16) (W (o := 10312) (v := p1.toNat) (by simp [formWords])) rfl, word_in (n := 16) (W (o := 10320) (v := 128) (by simp [formWords])) rfl,
      word_in (n := 16) (o := 5312) w2 (natW (by omega)), word_in (n := 16) (o := 5296) w1 (natW (by omega)), trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun z hl _ _ ↦ ?_, fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · have h1 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (cb + BitVec.ofInt 64 0) (cb + BitVec.ofInt 64 0)) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [zero64, int0] at h1
    exact absurd (of_decide_eq_true h1) hcb
  · have h1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 np) (BitVec.ofNat 64 pcap)) = true := hl.2.1.1
    rw [hcmp] at h1
    have h1 := of_decide_eq_false ((Bool.not_eq_true' _).mp h1)
    have B2 := B.leaf (more' := claimWords a pw i) hK (fun c hc ↦ List.mem_singleton.mp hc ▸ by simp [newBlocks]) [(0, 0, 8), (0, 648, 768), (1, 0, 8)] (by decide +kernel) (by decide +kernel) hW (by decide +kernel) rfl (fun _ h ↦ by simp [formWords, h])
    obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [(0, 0, 8), (0, 648, 768), (1, 0, 8)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) hW
    have he : Eqs st.data.dmem z.data.dmem (ofr m0 5296) 24 := Eqs.ofFrame k2.frame (by decide +kernel) (by decide)
    have hci := go_word' hl (r := 1) (o := 0) rfl (.var 23) (by decide +kernel) (x := BitVec.ofNat 64 i) rfl
    rw [off_zero, natW (by omega)] at hci
    exact .done _ (.inr ⟨hz, hl.2.2, σ', own, q, pcap, ⟨B2.adds (slots z _ _ _ hl (by decide +kernel)), h.mem, low_keep b1 k2.held (hnc _ hbo hbc) h.low, go_reg hl .rbx (.var 19) (by decide +kernel) rfl⟩,
      hp.keep b1 k2.held (hnc _ hfo hfc) (hnc _ h1o h1c) (hnc _ h2o h2c), usizeAt_of_wordAt hci (by omega), (patterns_keep hv he (k2.held.sub hpc')).1, (he.mono (by decide)).usize c0, by omega, go_reg hl .r14 (.var 30) (by decide +kernel) rfl,
      go_reg hl .r15 (.var 21) (by decide +kernel) rfl⟩)
  -- The `Vec` of the patterns is full.
  have h1 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 np) (BitVec.ofNat 64 pcap)) = false := hl.2.1.1
  rw [hcmp] at h1
  have h1 : np = pcap := of_decide_eq_true (by simpa using h1)
  subst h1
  obtain ⟨hk1, k2, -⟩ := hK (o := 0) (f' := openFrame + 8) [(0, 0, 8), (0, 648, 768), (1, 0, 8)] (by decide +kernel) (Nat.zero_add _) (by decide +kernel) hW
  refine patterns_grown (calls := calls) (len := np) (W' := [(cb, 8)]) (more' := claimWords a pw i) E hg hSr B hv c0 hnp (by omega) (fun c hc ↦ List.mem_singleton.mp hc ▸ by simp [newBlocks]) hk1 k2 (by decide +kernel) (by decide +kernel) rfl
    (fun _ h ↦ by simp [formWords, h]) hl.2.2.1 (go_reg hl .rdi (.ptr 0 5304) (by decide +kernel) (Blocks.ofr_ptr 5296)) hz (fun r σ3 own3 q' cap' hpc2 hsv hr2 hzx B2 hvg u0 hlt ↦ ?_) fun z hz ↦ .inl hz
  have hci := go_word' hl (r := 1) (o := 0) rfl (.var 23) (by decide +kernel) (x := BitVec.ofNat 64 i) rfl
  rw [off_zero, natW (by omega)] at hci
  have hws := slots z _ _ _ hl (by decide +kernel)
  exact .done _ (.inr ⟨hr2, hpc2.trans hl.2.2.2, σ3, own3, q', cap', ⟨B2.adds (hzx.words rfl hws), h.mem, low_keep b1 hzx.held h.mem (low_keep b1 k2.held (hnc _ hbo hbc) h.low), (hsv .rbx rfl).trans (go_reg hl .rbx (.var 19) (by decide +kernel) rfl)⟩,
    (hp.keep b1 k2.held (hnc _ hfo hfc) (hnc _ h1o h1c) (hnc _ h2o h2c)).keep b1 hzx.held (by simp [newBlocks]) (by simp [newBlocks]) (by simp [newBlocks]),
    Moves.usize (fun t ht ↦ hzx.held (cb, 8) (by simp [newBlocks]) _ (inRange_lt' ht)) (usizeAt_of_wordAt hci (by omega)), hvg, u0, hlt, (hsv .r14 rfl).trans (go_reg hl .r14 (.var 30) (by decide +kernel) rfl),
    (hsv .r15 rfl).trans (go_reg hl .r15 (.var 21) (by decide +kernel) rfl)⟩)

end

#guard_axioms patterns_grown
#guard_axioms pattern_framed

end ProverAsm.Whir.Open.Claims
