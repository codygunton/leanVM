module

public import ProverAsm.Whir.Open.RingTerms.Half
import all ProverAsm.Whir.Open.RingTerms.Walks
public meta import ProverAsm.Whir.Open.RingTerms.Walks
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
import ProverAsm.Whir.Open.Claims.NewPattern
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The ring's copy of the point (x86-64)

`point_made`: from directive 3302 to 3335, the point's elements are in a block of their own and all parts of the ring are there (`AtParts`), or the run ends at a refused allocation. An empty point gets no block.
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Whir.Open.Claims (go_reg go_word facs_same go_malloc go_copy zero64 eqN ultN)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks activeTerms

@[expose] public section

/-- **3463**: the block for the point's copy was refused. -/
def rR : Cut2 := tmpl 3463 [(.rdi, .lit 8)] [fw 32 (.var 18), fw 56 (.var 19)] [] 3467

sym_walk yR := run code jt cuts rR.i rR.S

/-- The words that the rest of the ring's stretch reads. -/
def restWords (a : OpenArgs) (e : BitVec 64 × Nat) (b : BitVec 64) : List (Nat × Nat) :=
  [(32, b.toNat), (408, 6), (144, ringBlock a.μ a.layout % 2 ^ openLane a), (120, 32 * openLane a), (80, 0), (160, e.1.toNat), (184, (off e.1 4632).toNat), (192, 6)]

/-- The words at 3335. -/
def partWords (a : OpenArgs) (e : BitVec 64 × Nat) (b tp t N hp : BitVec 64) (cap : Nat) : List (Nat × Nat) := (88, hp.toNat) :: (56, cap) :: (152, tp.toNat) :: (foldWords t N ++ restWords a e b)

/-- The block of the point's copy. -/
def pointBlock (a : OpenArgs) (zp : BitVec 64) : List (BitVec 64 × Nat) := if a.point.length = 0 then [] else [(zp, 24 * a.point.length)]

/-- **Elements from `p` on**, at a multiple of 8 that is not 0. -/
structure Elems (d : DataMem) (p : BitVec 64) (xs : List E) : Prop where
  es : EsAt d p xs
  ne : p ≠ 0
  align : p.toNat % 8 = 0

/-- **Directive 3335**: the parts of the ring are there: the `BitFold` at 10280, the blocks' table at `hp`, the point's copy at `zp`. -/
structure AtParts [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (b tp t N hp zp : BitVec 64) (cap hcap : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own (pointBlock a zp ++ [(hp, 24 * hcap), (N, 196608), (t, 795648), (tp, 24 * cap), (b, 32 * a.μ)]) (activeTerms a) (openClaims a).2.1.toList
    (partWords a e b tp t N hp cap) m
  room : 1024 ≤ cap ∧ cap < 2 ^ 63
  highs : 2 ^ (openLane a - 10) ≤ hcap ∧ hcap < 2 ^ 63
  few : 24 * a.point.length < 2 ^ 63
  fold : FoldBytes a t N m.dmem
  high : Elems m.dmem hp (highTable a).toList
  point : Elems m.dmem zp a.point
  facs : ∀ l (h : l < (ringFacs a).length), FactorAt m.dmem (off b (32 * l)) (ringFacs a)[l]
  rbx : reg m .rbx = BitVec.ofNat 64 hcap
  r12 : reg m .r12 = BitVec.ofNat 64 (2 ^ (openLane a - 10))
  rdx : reg m .rdx = BitVec.ofNat 64 a.point.length
  rdi : reg m .rdi = zp
  rbp : reg m .rbp = BitVec.ofNat 64 a.point.length

/-- **Directive 3315**: the block `zp` for the point's copy is there. -/
structure AtPointRoom [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (b tp t N hp zp : BitVec 64) (cap hcap : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(zp, 24 * a.point.length), (hp, 24 * hcap), (N, 196608), (t, 795648), (tp, 24 * cap), (b, 32 * a.μ)] (activeTerms a) (openClaims a).2.1.toList (halfWords a e pt b tp t N cap) m
  w88 : OfrWord m0 88 hp.toNat m
  new : zp ≠ 0 ∧ zp.toNat % 8 = 0
  some : a.point.length ≠ 0
  room : 1024 ≤ cap ∧ cap < 2 ^ 63
  highs : 2 ^ (openLane a - 10) ≤ hcap ∧ hcap < 2 ^ 63
  fold : FoldBytes a t N m.dmem
  high : Elems m.dmem hp (highTable a).toList
  facs : ∀ l (h : l < (ringFacs a).length), FactorAt m.dmem (off b (32 * l)) (ringFacs a)[l]
  rax : reg m .rax = zp
  rbx : reg m .rbx = BitVec.ofNat 64 hcap
  r12 : reg m .r12 = BitVec.ofNat 64 (2 ^ (openLane a - 10))
  rbp : reg m .rbp = BitVec.ofNat 64 a.point.length
  r15 : reg m .r15 = BitVec.ofNat 64 (24 * a.point.length)

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k cap hcap : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b tp t N hp zp : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

omit [Host] in
theorem Elems.keep {d d' : DataMem} {xs : List E} {c : BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)} (h : Elems d c.1 xs) (hs : OwnSame bs d d') (hc : xs.length ≠ 0 → c ∈ bs ∧ 24 * xs.length ≤ c.2) : Elems d' c.1 xs :=
  ⟨Eqs.es (fun i hi ↦ by
    obtain ⟨h1, h2⟩ := hc (by omega)
    exact hs _ h1 _ (inRange_lt' (by omega))) h.es, h.ne, h.align⟩

/-- **The ring claim's point has few elements**: its block is a held one. -/
theorem point_few (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m) : 24 * a.point.length < 2 ^ 63 ∧ (a.point.length ≠ 0 → pt ∈ own ∧ pt ∉ x ∧ 24 * a.point.length ≤ pt.2) := by
  obtain ⟨-, h1, -, h2, -⟩ := B.mid.room
  by_cases h0 : a.point.length = 0
  · exact ⟨by rw [h0]; decide, fun h ↦ absurd h0 h⟩
  have hct : ct ≠ 0 := by omega
  have h2 := h2 hct
  obtain ⟨hpo, hpx⟩ := freed_block B (b := pt) (by simp [openFreed, hct])
  have := (own_live B.mid.kept hpo).2.2.2.1
  exact ⟨by omega, fun _ ↦ ⟨hpo, hpx, by omega⟩⟩

theorem times_24 (x : Nat) : BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * x) := by
  rw [addW, mulW, mulW, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

theorem subPart : ∀ w ∈ (56, cap) :: (152, tp.toNat) :: (foldWords t N ++ restWords a e b), w ∈ halfWords a e pt b tp t N cap := fun w hw ↦ by
  simp only [halfWords, factorWords, ringWords, restWords, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw ⊢
  tauto

theorem highs_len (b1 : 16 ≤ a.μ) (h : 2 ^ (openLane a - 10) ≤ hcap) : 24 * (highTable a).toList.length ≤ 24 * hcap := by rw [Array.length_toList, highTable_size b1]; omega

/-- **The block was refused.** -/
theorem point_refused {R : MachineState → Prop} {r : MachineState} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (B2 : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F (halfWords a e pt b tp t N cap) r.data) (hroom : cap < 2 ^ 63)
    (hpc2 : r.pc = Host.addrOf (k + 3315)) (hx0 : reg r.data .rax = 0) (hstop : ∀ z, Reaches r z → RefusedExit z → R z) (rbx : reg r.data .rbx = BitVec.ofNat 64 hcap) (r12 : reg r.data .r12 = BitVec.ofNat 64 (2 ^ (openLane a - 10)))
    (rbp : reg r.data .rbp = BitVec.ofNat 64 a.point.length) (r15 : reg r.data .r15 = BitVec.ofNat 64 (24 * a.point.length)) : Eventually (step1 Host.exe) R r := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have hmc : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  have hc1 : ∀ {q : BitVec 64}, CmpOp.eq.apply .W64 (BinOp.and.apply .W64 q q) (BitVec.ofNat 64 0) = decide (q = 0) := zero64 _
  have hgot2 := clr_got E (kept_clr E.home (by omega) B2.mid.kept) hmc
  let g2 := ghosts m0 openFrame [gotAddr "memcpy", reg r.data .rax, BitVec.ofNat 64 hcap, BitVec.ofNat 64 (2 ^ (openLane a - 10)), BitVec.ofNat 64 a.point.length, BitVec.ofNat 64 (24 * a.point.length), pt.1]
  have hrs2 : rH.regions g2 = frameReg m0 openFrame 16 :: [(gotAddr "memcpy", 8)] := rfl
  refine built_go (s0 := r) E B2 [] (fun _ hb ↦ (nomatch hb)) yH hrs2 ⟨hgot2.1, trivial⟩ (List.pairwise_singleton _ _) hpc2 rfl ⟨rfl, rbx, r12, rbp, r15, trivial⟩
    ⟨word_in (n := 16) (B2.word (o := 128) (v := pt.1.toNat) (List.mem_of_getElem? (i := 19) rfl)) rfl, (by show WordAt _ (gotAddr "memcpy" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot2.2), trivial⟩ ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, trivial, rfl, trivial⟩ (.refl _)
    ⟨fun z2 hl2 hz2 hK2 ↦ ?_, fun z2 hl2 _ _ ↦ absurd hx0 (of_decide_eq_false (hc1.symm.trans hl2.2.1.2.1)), fun z2 hl2 _ _ ↦ absurd hx0 (of_decide_eq_false (hc1.symm.trans hl2.2.1.2.1)), trivial⟩
  have B3 := B2.leaf (more' := [(32, b.toNat), (56, cap)]) hK2 (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun w h ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> simp [halfWords, factorWords])
  let g3 := ghosts m0 openFrame [b, BitVec.ofNat 64 cap]
  have hrs3 : rR.regions g3 = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go (s0 := r) E B3 [] (fun _ hb ↦ (nomatch hb)) yR hrs3 trivial .nil hl2.2.2 rfl ⟨go_reg hl2 .rdi (.lit 8) (by decide +kernel) rfl, trivial⟩
    ⟨word_in (n := 16) (B3.word (o := 32) (v := b.toNat) List.mem_cons_self) rfl, word_in (n := 16) (B3.word (o := 56) (v := cap) (List.mem_of_getElem? (i := 1) rfl)) (natW (by omega)), trivial⟩ trivial trivial trivial trivial ⟨rfl, trivial⟩ hz2
    ⟨fun z3 hl3 hz3 _ ↦ .done _ (hstop z3 hz3 (.inl ⟨hl3.2.2.1, ?_⟩)), trivial⟩
  rw [go_reg hl3 .rdi (.lit 8) (by decide +kernel) rfl]; show BitVec.ofNat 64 8 ≠ 0; decide

/-- **The elements are copied**, from directive 3315 to 3335. -/
theorem point_copied {r : MachineState} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hcpy : MemcpySpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (H : AtPointRoom rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own b tp t N hp zp cap hcap r.data)
    (hpc2 : r.pc = Host.addrOf (k + 3315)) (hr2 : Reaches s0 r) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3335) ∧ ∃ σ2 own2, AtParts rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 b tp t N hp zp cap hcap z.data) r := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have hl6 : openLane a = a.μ - 6 := rfl
  have hp2 : 2 ^ (openLane a - 10) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
  have B2 := H.built
  have hx0 := H.new.1
  have h0 := H.some
  obtain ⟨hfew, hpt⟩ := point_few B2
  obtain ⟨hpo, hpx, hpl⟩ := hpt h0
  have hmc : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  have hc1 : ∀ {q : BitVec 64}, CmpOp.eq.apply .W64 (BinOp.and.apply .W64 q q) (BitVec.ofNat 64 0) = decide (q = 0) := zero64 _
  have c1 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 a.point.length) (BitVec.ofNat 64 a.point.length)) (BitVec.ofNat 64 0) = decide (a.point.length = 0) := by rw [andW, eqN (by omega) (by decide)]
  have hxo : ∀ c ∈ [(hp, 24 * hcap), (N, 196608), (t, 795648), (tp, 24 * cap), (b, 32 * a.μ)], c ∈ own.filter (· ≠ (zp, 24 * a.point.length)) := fun c hc ↦
    List.mem_filter.mpr ⟨B2.mid.held _ (List.mem_append_left _ (List.mem_cons_of_mem _ hc)), decide_eq_true fun h ↦ (List.nodup_cons.mp (List.nodup_append.mp B2.busy_nodup).1).1 (h ▸ hc)⟩
  have hpb : pointBlock a zp = [(zp, 24 * a.point.length)] := ite_eq_right h0
  have hgot2 := clr_got E (kept_clr E.home (by omega) B2.mid.kept) hmc
  let g2 := ghosts m0 openFrame [gotAddr "memcpy", zp, BitVec.ofNat 64 hcap, BitVec.ofNat 64 (2 ^ (openLane a - 10)), BitVec.ofNat 64 a.point.length, BitVec.ofNat 64 (24 * a.point.length), pt.1]
  have hrs2 : rH.regions g2 = frameReg m0 openFrame 16 :: [(gotAddr "memcpy", 8)] := rfl
  refine built_go E B2 [] (fun _ hb ↦ (nomatch hb)) yH hrs2 ⟨hgot2.1, trivial⟩ (List.pairwise_singleton _ _) hpc2 rfl ⟨H.rax, H.rbx, H.r12, H.rbp, H.r15, trivial⟩
    ⟨word_in (n := 16) (B2.word (o := 128) (v := pt.1.toNat) (List.mem_of_getElem? (i := 19) rfl)) rfl, (by show WordAt _ (gotAddr "memcpy" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot2.2), trivial⟩ ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, trivial, rfl, trivial⟩ hr2
    ⟨fun z2 hl2 _ _ ↦ absurd (of_decide_eq_true (hc1.symm.trans hl2.2.1.1)) hx0, fun z2 hl2 _ _ ↦ absurd (of_decide_eq_true (c1.symm.trans hl2.2.1.1)) h0, fun z2 hl2 hz2 hK2 ↦ ?_, trivial⟩
  have hc2 := leaf_call hK2 [(0, 0, 8), (0, 136, 144)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hne : (zp, 24 * a.point.length) ≠ pt := fun e ↦ hpx (e ▸ List.mem_cons_self)
  have w128 := go_word hrs2 hl2 128 (.var 21) (n := 2 ^ (openLane a - 10)) (by decide +kernel) (natW (by omega))
  have w88 := (hc2.2.word (o := 88) (by decide) (by decide) H.w88)
  refine go_copy (b := (zp, 24 * a.point.length)) (b' := pt) (n := 24 * a.point.length) (more' := (56, cap) :: (152, tp.toNat) :: (foldWords t N ++ restWords a e b)) E hcpy hSr B2 hc2 (by decide +kernel) rfl subPart List.mem_cons_self hpo hne (by omega)
    (Nat.le_refl _) hpl hl2.2.2.1 (go_reg hl2 .rdi (.var 19) (by decide +kernel) rfl) (go_reg hl2 .rsi (.var 24) (by decide +kernel) rfl) (by rw [go_reg hl2 .rdx (.var 23) (by decide +kernel) rfl]; exact natW (by omega)) hz2 fun y hpc3 hsv3 hcp hs4 hs5 hr3 B3 ↦ ?_
  have w128 := hs5.word (o := 128) (by decide) (by decide) w128
  have B4 := B3.add (hs5.word (o := 88) (by decide) (by decide) w88)
  have sv := fun (g' : Reg64) (v : Sym) {x : BitVec 64} (hg : calleeSaved g' = true) (h : yH.S2.reg g' = some v) (hx : v.eval (rH.envAt k g2 r.data) = x) ↦ (hsv3 g' hg).trans (go_reg hl2 g' v h hx)
  let g3 := ghosts m0 openFrame [BitVec.ofNat 64 hcap, BitVec.ofNat 64 a.point.length, BitVec.ofNat 64 a.point.length, zp, BitVec.ofNat 64 (2 ^ (openLane a - 10))]
  have hrs3 : rI.regions g3 = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B4 [] (fun _ hb ↦ (nomatch hb)) yI hrs3 trivial .nil (hpc3.trans hl2.2.2.2) rfl ⟨sv .rbx (.var 20) rfl (by decide +kernel) rfl, sv .r12 (.var 22) rfl (by decide +kernel) rfl, sv .rbp (.var 22) rfl (by decide +kernel) rfl, sv .r15 (.var 19) rfl (by decide +kernel) rfl, trivial⟩
    ⟨word_in (n := 16) w128 (natW (by omega)), trivial⟩ trivial trivial trivial trivial ⟨trivial, trivial⟩ hr3 ⟨fun z hl3 hz3 hK3 ↦ ?_, trivial⟩
  obtain ⟨-, k3, -⟩ := hK3 (o := 8) (f' := openFrame) [] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (fun _ h ↦ (nomatch h))
  have B5 := B4.leaf (more' := partWords a e b tp t N hp cap) hK3 (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h)
  have ho : OwnSame (own.filter (· ≠ (zp, 24 * a.point.length))) r.data.dmem z.data.dmem := hs4.held.trans (k3.held.sub fun c hc ↦ List.mem_filter.mpr ⟨(List.mem_filter.mp hc).1, rfl⟩)
  have hzl := own_live B2.mid.kept (b := (zp, 24 * a.point.length)) (B2.mid.held _ (List.mem_append_left _ List.mem_cons_self))
  have hpe : EsAt z.data.dmem zp a.point := by
    obtain ⟨-, -, -, -, -, v6, v7⟩ := ring_vec B2
    have h1 := esBytes_of v7
    refine ⟨hzl.2.1, fun i hi ↦ ?_⟩
    have hi' : i < 24 * a.point.length := by rwa [length_flatMap NativeProver.Transcript.length_toBytes] at hi
    exact (k3.held (zp, 24 * a.point.length) (List.mem_filter.mpr ⟨B2.mid.held _ (List.mem_append_left _ List.mem_cons_self), rfl⟩) _ (inRange_lt' hi')).trans ((hcp i hi').trans (h1 i hi))
  exact .done _ ⟨hz3, hl3.2.2, σ', own, ⟨by rw [hpb]; exact B5, H.room, H.highs, hfew, H.fold.keep b1 ho (hxo _ (by simp)) (hxo _ (by simp)), H.high.keep (c := (hp, 24 * hcap)) ho fun _ ↦ ⟨hxo _ (by simp), highs_len b1 H.highs.1⟩,
    ⟨hpe, H.new.1, H.new.2⟩, fun l hl' ↦ facs_same (b := (b, 32 * a.μ)) ho (hxo _ (by simp)) (by rw [ringFacs_length] at hl'; simp only; omega) (H.facs l hl'),
    go_reg hl3 .rbx (.var 18) (by decide +kernel) rfl, go_reg hl3 .r12 (.var 22) (by decide +kernel) rfl, go_reg hl3 .rdx (.var 19) (by decide +kernel) rfl, go_reg hl3 .rdi (.var 21) (by decide +kernel) rfl, go_reg hl3 .rbp (.var 20) (by decide +kernel) rfl⟩⟩

/-- **The point's copy**, from directive 3302 to 3335. -/
theorem point_made (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (h : AtHigh rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own b tp t N hp cap hcap st.data)
    (hpc : st.pc = Host.addrOf (k + 3302)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3335) ∧ ∃ σ2 own2 zp, AtParts rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 b tp t N hp zp cap hcap z.data)) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have hl6 : openLane a = a.μ - 6 := rfl
  have hp2 : 2 ^ (openLane a - 10) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
  have B := h.built
  have hhi := h.highs
  obtain ⟨hfew, hpt⟩ := point_few B
  have hxo : ∀ c ∈ [(hp, 24 * hcap), (N, 196608), (t, 795648), (tp, 24 * cap), (b, 32 * a.μ)], c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hH : Elems st.data.dmem hp (highTable a).toList := by
    obtain ⟨-, -, -, v4, v5, v6, v7⟩ := h.high
    exact ⟨⟨v6, esBytes_of v7⟩, v4, v5⟩
  have hsub : ∀ w ∈ halfWords a e pt b tp t N cap, w ∈ (640, hcap) :: (648, hp.toNat) :: (656, 2 ^ (openLane a - 10)) :: halfWords a e pt b tp t N cap := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hms : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E (kept_clr E.home (by omega) B.mid.kept) hms
  let g := ghosts m0 openFrame [gotAddr "malloc", BitVec.ofNat 64 hcap, hp, BitVec.ofNat 64 a.point.length, BitVec.ofNat 64 (2 ^ (openLane a - 10))]
  have hrs : rG.regions g = frameReg m0 openFrame 16 :: [(gotAddr "malloc", 8)] := rfl
  have c0 : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 a.point.length) (BitVec.ofNat 64 384307168202282325) && !CmpOp.eq.apply .W64 (BitVec.ofNat 64 a.point.length) (BitVec.ofNat 64 384307168202282325)) = false := by
    rw [ultN (by omega) (by decide), eqN (by omega) (by decide)]
    by_cases h1 : a.point.length < 384307168202282325
    · rw [decide_eq_true h1]; rfl
    · rw [decide_eq_true (show a.point.length = 384307168202282325 by omega), Bool.not_true, Bool.and_false]
  have c1 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 a.point.length) (BitVec.ofNat 64 a.point.length)) (BitVec.ofNat 64 0) = decide (a.point.length = 0) := by rw [andW, eqN (by omega) (by decide)]
  have c2 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 a.point.length) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 a.point.length) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))) (BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 a.point.length) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 a.point.length) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)))) (BitVec.ofNat 64 0) = decide (24 * a.point.length = 0) := by rw [times_24, andW, eqN (by omega) (by decide)]
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) yG hrs ⟨hgot.1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.rbp, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 640) (v := hcap) List.mem_cons_self) (natW (by omega)), word_in (n := 16) (B.word (o := 648) (v := hp.toNat) (List.mem_of_getElem? (i := 1) rfl)) rfl,
      word_in (n := 16) (B.word (o := 656) (v := 2 ^ (openLane a - 10)) (List.mem_of_getElem? (i := 2) rfl)) (natW (by omega)), word_in (n := 16) (B.word (o := 168) (v := 384307168202282325) (List.mem_of_getElem? (i := 19) rfl)) rfl,
      (by show WordAt _ (gotAddr "malloc" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial, rfl, trivial⟩ hr ⟨fun z hl _ _ ↦ absurd (c0.symm.trans hl.2.1.1) (by decide), fun z hl hz hK ↦ ?_, fun z hl _ _ ↦ ?_, fun c hl hz hK ↦ ?_, trivial⟩
  · -- An empty point gets no block.
    have h0 : a.point.length = 0 := of_decide_eq_true (c1.symm.trans hl.2.1.1)
    obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [(0, 96, 104)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (frame_writes (by decide +kernel))
    have B2 := B.leaf (more' := (56, cap) :: (152, tp.toNat) :: (foldWords t N ++ restWords a e b)) hK (fun _ hb ↦ (nomatch hb)) [(0, 96, 104)] (by decide +kernel) (by decide +kernel) (frame_writes (by decide +kernel)) (by decide +kernel) rfl (fun w hw ↦ hsub w (subPart w hw))
    have ho : OwnSame own st.data.dmem z.data.dmem := k2.held.sub fun c hc ↦ List.mem_filter.mpr ⟨hc, rfl⟩
    have w88 := go_word hrs hl 88 (.var 20) (n := hp.toNat) (by decide +kernel) rfl
    have hpb : pointBlock a 8#64 = [] := ite_eq_left h0
    refine .done _ (.inr ⟨hz, hl.2.2, σ', own, 8#64, ⟨by rw [hpb]; exact B2.add w88, h.room, h.highs, hfew, h.fold.keep b1 ho (hxo _ (by simp)) (hxo _ (by simp)), hH.keep (c := (hp, 24 * hcap)) ho fun _ ↦ ⟨hxo _ (by simp), highs_len b1 hhi.1⟩, ?_,
      fun l hl' ↦ facs_same (b := (b, 32 * a.μ)) ho (hxo _ (by simp)) (by rw [ringFacs_length] at hl'; simp only; omega) (h.facs l hl'),
      go_reg hl .rbx (.var 19) (by decide +kernel) rfl, go_reg hl .r12 (.var 22) (by decide +kernel) rfl, go_reg hl .rdx (.lit 0) (by decide +kernel) (by rw [h0]; rfl), go_reg hl .rdi (.lit 8) (by decide +kernel) rfl, go_reg hl .rbp (.var 21) (by decide +kernel) rfl⟩⟩)
    rw [List.eq_nil_of_length_eq_zero h0]
    exact ⟨⟨by unfold NoWrap; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, by decide, by decide⟩
  · have h0 : a.point.length ≠ 0 := of_decide_eq_false (c1.symm.trans hl.2.1.1)
    have := of_decide_eq_true (c2.symm.trans hl.2.1.2.1)
    omega
  have h0 : a.point.length ≠ 0 := by
    have := of_decide_eq_false (c2.symm.trans hl.2.1.1)
    omega
  obtain ⟨hpo, hpx, hpl⟩ := hpt h0
  have hc := leaf_call hK [(0, 0, 8), (0, 96, 104)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have w88 := go_word hrs hl 88 (.var 20) (n := hp.toNat) (by decide +kernel) rfl
  refine go_malloc (calls := calls) (N := 24 * a.point.length) (more' := halfWords a e pt b tp t N cap) E hmal hSr B hc (by decide +kernel) rfl hsub hl.2.2.1 (i := 3314) hl.2.2.2 (malloc_site (by decide +kernel))
    (by rw [go_reg hl .rdi (.bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 2))) (by decide +kernel) (times_24 _)]; exact natW (by omega)) (by omega) hz fun r σ2 hpc2 hsv hs2 hs3 hr2 hx ↦ ?_
  have rbx := (hsv .rbx rfl).trans (go_reg hl .rbx (.var 19) (by decide +kernel) rfl)
  have r12 := (hsv .r12 rfl).trans (go_reg hl .r12 (.var 22) (by decide +kernel) rfl)
  have rbp := (hsv .rbp rfl).trans (go_reg hl .rbp (.var 21) (by decide +kernel) rfl)
  have r15 := (hsv .r15 rfl).trans (go_reg hl .r15 (.bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 2))) (by decide +kernel) (times_24 _))
  have w88 := hs3.word (o := 88) (by decide) (by decide) w88
  rcases hx with ⟨hx0, hstop, B2⟩ | ⟨hx0, hal, hnm, B2⟩
  · exact point_refused E B2 h.room.2 hpc2 hx0 (fun z hz hf ↦ .inl (hstop z hz hf)) rbx r12 rbp r15
  · exact (point_copied E hcpy hSr ⟨B2, w88, ⟨hx0, hal 3 (by decide) (by omega)⟩, h0, h.room, h.highs, h.fold.keep b1 hs2.held (hxo _ (by simp)) (hxo _ (by simp)), hH.keep (c := (hp, 24 * hcap)) hs2.held fun _ ↦ ⟨hxo _ (by simp), highs_len b1 hhi.1⟩,
      fun l hl' ↦ facs_same (b := (b, 32 * a.μ)) hs2.held (hxo _ (by simp)) (by rw [ringFacs_length] at hl'; simp only; omega) (h.facs l hl'), rfl, rbx, r12, rbp, r15⟩ hpc2 hr2).mono fun z ⟨h1, h2, σ3, own3, h3⟩ ↦ .inr ⟨h1, h2, σ3, own3, _, h3⟩

end

#guard_axioms point_made

end ProverAsm.Whir.Open.RingTerms
