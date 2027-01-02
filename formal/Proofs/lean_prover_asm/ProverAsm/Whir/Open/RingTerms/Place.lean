module

public import ProverAsm.Whir.Open.RingTerms.Slot
import all ProverAsm.Whir.Open.RingTerms.Walks
public meta import ProverAsm.Whir.Open.RingTerms.Walks
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The ring goes to its place (x86-64)

`ring_placed`: from directive 3361 to 3374, the ring is the one of the terms (`AtRinged`). `low_freed`: to 3381, the low factors' table is freed.
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Whir.Open.Claims (go_reg go_word go_word' go_free facs_same range_ex eqN)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks activeTerms

@[expose] public section

/-- **3361**: the ring goes to region 1. -/
def rS : Cut2 := { tmpl 3361 [(.rbx, .var 19)]
  [fw 5328 (.var 20), fw 640 (.var 21), fw 648 (.var 22), fw 656 (.var 23), fw 664 (.var 24), fw 672 (.var 25), fw 680 (.var 26), fw 688 (.var 27), fw 696 (.var 28), fw 704 (.var 29), fw 712 (.var 30), fw 720 (.var 31), fw 728 (.var 32), fw 736 (.var 33), fw 744 (.var 34), fw 752 (.var 35)]
  [(18, 120)] with
  aliases := [(.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 19) (.lit 120)), 1, 0)] }

/-- **3374**: the low factors' table, at 23, is freed. Region 1 is the GOT slot of `free`. -/
def rT : Cut2 := tmpl 3374 [(.rbx, .var 19)] [fw 56 (.var 20), fw 16 (.var 21), fw 72 (.var 22), fw 152 (.var 23), ⟨1, 0, 8, .label "free"⟩] [(18, 8)] 3381 [(gotLabel "free", 1)] [1]

sym_walk yS := run code jt [3374] rS.i rS.S
sym_walk yT := run code jt cuts rT.i rT.S

/-- **Directives 3374, 3381**: the ring is in the terms; `x` are the body's other blocks and `F` the lanes' factors. -/
structure AtRinged [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (b : BitVec 64) (x : List (BitVec 64 × Nat)) (ws : List (Nat × Nat)) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own (x ++ [(b, 32 * a.μ)]) (ringedTerms a) (openClaims a).2.1.toList (ws ++ restWords a e b) m
  facs : ∀ l (h : l < (ringFacs a).length), FactorAt m.dmem (off b (32 * l)) (ringFacs a)[l]
  rbx : reg m .rbx = 1

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k cap hcap rcap : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b tp t N hp zp q : BitVec 64}

local notation "Ringed'" => AtRinged rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

/-- **The ring goes to its place**, from directive 3361 to 3374. -/
theorem ring_placed (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : AtSlot rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own b tp t N hp zp q cap hcap rcap st.data) (hpc : st.pc = Host.addrOf (k + 3361)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3374) ∧ Ringed' σ' own b [(tp, 24 * cap)] [(56, cap), (152, tp.toNat)] z.data) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have B := h.built
  have hhi := h.highs
  obtain ⟨c0, c3, hr0, hr63, hal⟩ := h.rings
  have hxo : ∀ c ∈ partBlocks a b tp t N hp zp cap hcap, c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hn0 : (activeTerms a).rings = [] := by unfold activeTerms; rfl
  have hqm : (q, 120 * rcap) ∈ ringsBlocks st.data.dmem (ofr m0 5320) (activeTerms a).rings.length := by
    unfold ringsBlocks
    refine List.mem_append_left _ ?_
    rw [Claims.vecBlock_one c0 (by rw [ofr_off]; exact c3) (by omega)]
    exact List.mem_cons_self
  obtain ⟨hqo, hqx⟩ := B.rgs _ hqm
  have hlq := own_live B.mid.kept hqo
  simp only at hlq
  have hs := clr_own E (kept_clr E.home (by omega) B.mid.kept) hqo (o := 0) (n := 120) (by simp only; omega) (by decide)
  rw [off_zero] at hs
  let g := ghosts m0 openFrame [q, BitVec.ofNat 64 0, q, BitVec.ofNat 64 (128), BitVec.ofNat 64 (t.toNat), BitVec.ofNat 64 (128), BitVec.ofNat 64 (3072), BitVec.ofNat 64 (N.toNat), BitVec.ofNat 64 (3072), BitVec.ofNat 64 (128), BitVec.ofNat 64 (hcap), BitVec.ofNat 64 (hp.toNat), BitVec.ofNat 64 (2 ^ (openLane a - 10)), BitVec.ofNat 64 (a.point.length), BitVec.ofNat 64 (zp.toNat), BitVec.ofNat 64 (a.point.length), BitVec.ofNat 64 (ringBlock a.μ a.layout % 2 ^ openLane a), BitVec.ofNat 64 (a.rest.length)]
  have hrs : rS.regions g = frameReg m0 openFrame 16 :: [(q, 120)] := rfl
  have W : ∀ (i : Nat) {o v : Nat}, (ringSlot a t N hp zp hcap)[i]? = some (o, v) → WordAt st.data.dmem ((rS.envAt k g st.data).base 0 + BitVec.ofNat 64 (640 + o + 8)) 8 (BitVec.ofNat 64 v).toNat := fun i o v hi ↦ by
    have h1 := h.slot _ (List.mem_of_getElem? hi)
    exact word_in (n := 16) h1 (natW h1.lt)
  refine built_go E B [(q, 120 * rcap)] (fun c hc ↦ List.mem_singleton.mp hc ▸ hqo) yS hrs ⟨hs, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.rbx, trivial⟩
    ⟨word_in (n := 16) (o := 5328) (wordAt_of_usizeAt c3) rfl, W 0 (o := 0) (v := 128) rfl, W 1 (o := 8) (v := t.toNat) rfl, W 2 (o := 16) (v := 128) rfl, W 3 (o := 24) (v := 3072) rfl, W 4 (o := 32) (v := N.toNat) rfl, W 5 (o := 40) (v := 3072) rfl, W 6 (o := 48) (v := 128) rfl, W 7 (o := 56) (v := hcap) rfl, W 8 (o := 64) (v := hp.toNat) rfl, W 9 (o := 72) (v := 2 ^ (openLane a - 10)) rfl, W 10 (o := 80) (v := a.point.length) rfl, W 11 (o := 88) (v := zp.toNat) rfl, W 12 (o := 96) (v := a.point.length) rfl, W 13 (o := 104) (v := ringBlock a.μ a.layout % 2 ^ openLane a) rfl, W 14 (o := 112) (v := a.rest.length) rfl, trivial⟩
    trivial ⟨?_, trivial⟩ trivial trivial ⟨trivial, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  · show BinOp.add.apply .W64 q (BinOp.mul.apply .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 120)) = q + BitVec.ofInt 64 0
    rw [int0, addW, mulW, ← BitVec.ofNat_mul, Nat.zero_mul]
    exact BitVec.add_zero q
  have hW : WritesIn rS g [(q, 120 * rcap)] [(0, 5344, 5352), (1, 0, 120)] := fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl ⟨rfl, by decide⟩
    · obtain rfl := List.mem_singleton.mp hp
      refine .inr ⟨by decide, fun b' n hb' ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact ⟨by decide, _, List.mem_cons_self, fun q' hq ↦ Nat.lt_of_lt_of_le hq (by omega)⟩
  obtain ⟨k1, k2, -⟩ := hK (o := 8) (f' := openFrame) [(0, 5344, 5352), (1, 0, 120)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) hW
  have hxq : ∀ c ∈ partBlocks a b tp t N hp zp cap hcap, c ∈ own.filter (· ∉ [(q, 120 * rcap)]) := fun c hc ↦ List.mem_filter.mpr ⟨hxo c hc, decide_eq_true fun h ↦ hqx (List.mem_singleton.mp h ▸ hc)⟩
  obtain ⟨p1, p2, p3, p4⟩ := parts_keep b1 hhi.1 k2.held hxq h.fold h.high h.point h.facs
  -- The ring's fifteen words.
  have f : ∀ (i : Nat) {o v : Nat}, (ringSlot a t N hp zp hcap)[i]? = some (o, v) → hasWord rS yS.S0 1 o (.var (21 + i)) = true → (rS.envAt k g st.data).vars (21 + i) = BitVec.ofNat 64 v → UsizeAt z.data.dmem (off q o) v := fun i o v hi hh hx ↦ by
    have hv := (h.slot _ (List.mem_of_getElem? hi)).lt
    have := go_word' hl (r := 1) (o := o) rfl (.var (21 + i)) hh hx
    rw [natW hv] at this
    exact usizeAt_of_wordAt this hv
  have hA : AllOf (fun w : Nat × Nat ↦ UsizeAt z.data.dmem (off q w.1) w.2) (ringSlot a t N hp zp hcap) := ⟨f 0 (o := 0) (v := 128) rfl (by decide +kernel) rfl, f 1 (o := 8) (v := t.toNat) rfl (by decide +kernel) rfl, f 2 (o := 16) (v := 128) rfl (by decide +kernel) rfl, f 3 (o := 24) (v := 3072) rfl (by decide +kernel) rfl, f 4 (o := 32) (v := N.toNat) rfl (by decide +kernel) rfl, f 5 (o := 40) (v := 3072) rfl (by decide +kernel) rfl,
    f 6 (o := 48) (v := 128) rfl (by decide +kernel) rfl, f 7 (o := 56) (v := hcap) rfl (by decide +kernel) rfl, f 8 (o := 64) (v := hp.toNat) rfl (by decide +kernel) rfl, f 9 (o := 72) (v := 2 ^ (openLane a - 10)) rfl (by decide +kernel) rfl, f 10 (o := 80) (v := a.point.length) rfl (by decide +kernel) rfl, f 11 (o := 88) (v := zp.toNat) rfl (by decide +kernel) rfl, f 12 (o := 96) (v := a.point.length) rfl (by decide +kernel) rfl, f 13 (o := 104) (v := ringBlock a.μ a.layout % 2 ^ openLane a) rfl (by decide +kernel) rfl, f 14 (o := 112) (v := a.rest.length) rfl (by decide +kernel) rfl, trivial⟩
  have ht := own_live B.mid.kept (hxo (t, 795648) (parts_mem.mpr (by simp)))
  have hN := own_live B.mid.kept (hxo (N, 196608) (parts_mem.mpr (by simp)))
  obtain ⟨hring, hblk⟩ := slot_ring b1 (fun w hw ↦ mem_of_allOf hA hw) p1 p2 p3 hhi h.few ⟨ht.2.2.1, ht.2.1⟩ ⟨hN.2.2.1, hN.2.1⟩
  have hlen2 : UsizeAt z.data.dmem (ofr m0 5336) 1 := usizeAt_of_wordAt (go_word hrs hl 5336 (.bin .add .W64 (.var 19) (.lit 1)) (n := 1) (by decide +kernel) rfl) (by decide)
  have B2 := B.push_ring (P := ringOf a) (x' := [(tp, 24 * cap), (b, 32 * a.μ)]) (more' := tailWords a e b tp cap) hn0 c0 c3 hr0 hr63 hal k1 k2 (by decide +kernel) (Eqs.ofFrame k2.frame (by decide +kernel) (by decide)) hlen2 hring hblk (List.perm_iff_count.mpr fun c ↦ by
      simp only [partBlocks, List.count_append, List.count_cons, List.count_nil]
      omega) (k2.words rfl fun w hw ↦ B.mid.more w hw)
  exact .done _ ⟨hz, hl.2.2, B2, p4, go_reg hl .rbx (.bin .add .W64 (.var 19) (.lit 1)) (by decide +kernel) rfl⟩

/-- **The low factors' table is freed**, from directive 3374 to 3381. -/
theorem low_freed (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hcap : 1024 ≤ cap ∧ cap < 2 ^ 63) (h : Ringed' σ' own b [(tp, 24 * cap)] [(56, cap), (152, tp.toNat)] st.data)
    (hpc : st.pc = Host.addrOf (k + 3374)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3381) ∧ (∃ σ2 own2, Ringed' σ2 own2 b [] [] z.data) ∧ reg z.data .r15 = a.stackVec ∧ reg z.data .rbp = BitVec.ofNat 64 a.μ) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have b2 := (Blocks.stack_facts E.pre).2.1
  have B := h.built
  have hfs : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E (kept_clr E.home (by omega) B.mid.kept) hfs
  have hbo : (b, 32 * a.μ) ∈ own := B.mid.held _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hne : (b, 32 * a.μ) ≠ (tp, 24 * cap) := fun e ↦ (List.nodup_cons.mp (List.nodup_append.mp B.busy_nodup).1).1 (e ▸ List.mem_cons_self)
  let g := ghosts m0 openFrame [gotAddr "free", 1, BitVec.ofNat 64 cap, a.stackVec, BitVec.ofNat 64 a.μ, tp]
  have hrs : rT.regions g = frameReg m0 openFrame 16 :: [(gotAddr "free", 8)] := rfl
  have c0 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 cap) (BitVec.ofNat 64 0) = false := by rw [eqN (by omega) (by decide)]; exact decide_eq_false (by omega)
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) yT hrs ⟨hgot.1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.rbx, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 56) (v := cap) List.mem_cons_self) (natW (by omega)), word_in (n := 16) (B.late (o := 16) (v := a.stackVec.toNat) (by simp [openLate])) rfl, word_in (n := 16) (B.late (o := 72) (v := a.μ) (by simp [openLate])) (natW (by omega)),
      word_in (n := 16) (B.word (o := 152) (v := tp.toNat) (List.mem_of_getElem? (i := 1) rfl)) rfl, (by show WordAt _ (gotAddr "free" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, rfl, trivial⟩ hr ⟨fun z hl _ _ ↦ absurd (c0.symm.trans hl.2.1.1) (by decide), fun c hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine go_free (b := (tp, 24 * cap)) (x := [(b, 32 * a.μ)]) (more' := restWords a e b) E hfree hSr B hc (by decide +kernel) rfl (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hl.2.2.1 (go_reg hl .rdi (.var 23) (by decide +kernel) rfl) hz
    fun r σ2 hpc2 hsv hs2 _ hr2 B2 ↦ .done _ ⟨hr2, hpc2.trans hl.2.2.2, ⟨σ2, _, B2, fun l hl' ↦ facs_same (b := (b, 32 * a.μ)) hs2.held (List.mem_filter.mpr ⟨hbo, decide_eq_true hne⟩) (by rw [ringFacs_length] at hl'; simp only; omega) (h.facs l hl'),
      (hsv .rbx rfl).trans (go_reg hl .rbx (.var 19) (by decide +kernel) rfl)⟩, (hsv .r15 rfl).trans (go_reg hl .r15 (.var 21) (by decide +kernel) rfl), (hsv .rbp rfl).trans (go_reg hl .rbp (.var 22) (by decide +kernel) rfl)⟩

end

#guard_axioms ring_placed
#guard_axioms low_freed

end ProverAsm.Whir.Open.RingTerms
