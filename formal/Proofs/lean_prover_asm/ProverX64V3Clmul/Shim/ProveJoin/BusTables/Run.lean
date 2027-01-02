module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Loop
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Walks
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Bus.X64.Sret.Bufs
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The whole stretch in the kit

`Given`: what the stretch reads at the bus's return. `run`: from there, the draw of `ξ`, its powers, the array, the loop, the free of the powers, to the call of the table sumcheck; or a call that may end in a refused allocation ends so.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.RawVec
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Contract.Bus.TableInputs
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverAsm.Statement.TranscriptTier (FsAt DuplexSpec duplexed RcAt duplexSym)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4000

@[expose] public section

/-- **What the stretch reads** at the bus's return: the three sides' `Vec`s of forms, the point's `Vec` (`zp`, `zl`), and the words and blocks of the loop but the powers. -/
structure Given (m0 : MachineData) (own : List (BitVec 64 × Nat)) (L : LoopIn) (zp : BitVec 64) (zl : Nat) (d : DataMem) : Prop where
  sides : ∀ l < 3, WordAt d (fr m0 (536 + 24 * l)) 8 (L.P l).toNat ∧ WordAt d (fr m0 (544 + 24 * l)) 8 6
  point : WordAt d (fr m0 512) 8 zp.toNat ∧ WordAt d (fr m0 520) 8 (BitVec.ofNat 64 zl).toNat
  cols : WordAt d (fr m0 144) 8 L.cols
  spanp : WordAt d (fr m0 96) 8 L.spans.toNat
  slices : WordAt d (fr m0 120) 8 L.slices.toNat
  taus : ∀ t < 6, WordAt d (fr m0 (2008 + 8 * t)) 8 (L.tau t)
  spans : (L.spans, 96) ∈ own ∧ ∀ t < 6, WordAt d (L.spans + BitVec.ofNat 64 (16 * t)) 8 (L.sta t) ∧ WordAt d (L.spans + BitVec.ofNat 64 (16 * t + 8)) 8 (L.wid t)
  arrays : ∀ l < 3, ∃ b ∈ own, b.1 = L.P l ∧ 432 ≤ b.2
  forms : ∀ l < 3, ∀ t < 6, ∃ cp pp, FormAt d (L.P l + BitVec.ofNat 64 (72 * t)) cp pp (L.form l t) ∧ Held own cp (24 * (L.form l t).coeffs.size) ∧ Held own pp (40 * (L.form l t).prods.length)

/-- The frame's ranges that the stretch writes. -/
abbrev runW : List (Nat × Nat) := [(72, 96), (104, 120), (136, 144), (160, 168), (192, 200), (224, 248), (272, 280), (288, 392), (456, 480), (816, 824), (848, 872), (920, 952), (960, 1200), (1256, 1264), (1344, 1416), (1680, 1696), (1712, 1784)]

/-- The read-only data of the three callees. -/
structure RunRo [Host] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks rw : List (BitVec 64 × Nat)) (m0 : MachineData) : Prop where
  scaled : ScaledRo S σ T pool wp tb cell sc blocks rw m0
  powers : RoAt S σ T pool wp tb cell sc blocks rw m0 (ProverAsm.Statement.tableRegions powersTables) ∧ ProverAsm.Statement.TablesAt m0 S powersTables ∧ ∀ r ∈ ProverAsm.Statement.tableRegions powersTables, 0 < r.2 ∧ GotApart r.1 r.2
  round : RoAt S σ T pool wp tb cell sc blocks rw m0 [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] ∧ RcAt m0.dmem

end

public section

/-- `Given` where the code wrote neither its words nor its blocks. -/
theorem Given.keep {m0 : MachineData} {own : List (BitVec 64 × Nat)} {L : LoopIn} {zp : BitVec 64} {zl : Nat} {d d' : DataMem} {W : List (Nat × Nat)} (h : Given m0 own L zp zl d) (hf : FrSame m0 W d d') (hs : OwnSame own d d') (hw : ∀ b ∈ own, NoWrap b.1 b.2)
    (hc : ([(96, 8), (120, 8), (144, 8), (512, 88), (2008, 48)].all fun r ↦ clear W r.1 r.2) = true) : Given m0 own L zp zl d' := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hc
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  have part : ∀ {o n o' v : Nat}, clear W o n = true → o ≤ o' → o' + 8 ≤ o + n → o + n ≤ 2888 → WordAt d (fr m0 o') 8 v → WordAt d' (fr m0 o') 8 v := fun {o n o' v} hc h1 h2 h3 hw ↦ hw.of_agree fun i hi ↦ by
    have := hf.byte (i := o' - o + i) hc h3 (by omega)
    rwa [← fr_add, show o + (o' - o + i) = o' + i by omega, fr_add] at this
  have blk : ∀ {p : BitVec 64} {z : Nat}, (p, z) ∈ own → ∀ {o v : Nat}, o + 8 ≤ z → WordAt d (p + BitVec.ofNat 64 o) 8 v → WordAt d' (p + BitVec.ofNat 64 o) 8 v := fun {p z} hm {o v} ho hx ↦ hx.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ hm _ (inRange_lt' (by simp only; omega))
  refine
    { sides := fun l hl ↦ ⟨part c4 (by omega) (by omega) (by omega) (h.sides l hl).1, part c4 (by omega) (by omega) (by omega) (h.sides l hl).2⟩
      point := ⟨part c4 (by omega) (by omega) (by omega) h.point.1, part c4 (by omega) (by omega) (by omega) h.point.2⟩
      cols := part c3 (by omega) (by omega) (by omega) h.cols, spanp := part c1 (by omega) (by omega) (by omega) h.spanp, slices := part c2 (by omega) (by omega) (by omega) h.slices
      taus := fun t ht ↦ part c5 (by omega) (by omega) (by omega) (h.taus t ht)
      spans := ⟨h.spans.1, fun t ht ↦ ⟨blk h.spans.1 (by omega) (h.spans.2 t ht).1, blk h.spans.1 (by omega) (h.spans.2 t ht).2⟩⟩
      arrays := h.arrays
      forms := fun l hl t ht ↦ ?_ }
  obtain ⟨cp, pp, hF, hc, hp⟩ := h.forms l hl t ht
  obtain ⟨b, hb, e, hz⟩ := h.arrays l hl
  have hw := hw b hb
  refine ⟨cp, pp, formAt_keep hF hs hb (fun i hi ↦ ?_) hc hp, hc, hp⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← e]
  exact inRange_lt' (by omega)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k zl : Nat} {zp : BitVec 64} {s0 st : MachineState} {R : MachineState → Prop} {L : LoopIn} {sp : Sponge}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **The draw of `ξ`**, where no grind's challenge waits. -/
theorem draw (hdu : DuplexSpec) (hSr : Sr + 2888 + 112 ≤ S) (h296 : 296 ≤ Sr) (hpl : Placed peCode k) (Ro : RunRo S σ T pool wp tb cell sc blocks rw m0) (hpc : st.pc = Host.addrOf (k + 4854))
    (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (hs : Reaches s0 st) (hF : FsAt st.data.dmem (fr m0 960) sp) (hg : sp.ground = none) (r1 : reg st.data .rbx = L.spans)
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 4868) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → reg st'.data .rbx = L.spans → BytesAt st'.data.dmem (fr m0 928) (challengeOf (duplexed sp).state).toBytes →
      FsAt st'.data.dmem (fr m0 960) (duplexed sp) → FrSame m0 [(240, 248), (272, 280), (928, 952), (960, 1200)] st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have tag := ProverAsm.Transcript.X64Tier.FsAt.tag_zero hF hg
  refine go H hpl h okXi [L.spans] 0 (by decide) rfl hpc (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) hs ⟨r1, trivial⟩ ⟨?_, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial⟩ (by decide) ⟨fun st1 G hk ↦ ?_, trivial⟩
  · refine ⟨fun i hi ↦ ?_, ?_⟩
    · obtain rfl : i = 0 := by simp only at hi; omega
      exact (congrArg Option.isSome (tag 0 (by omega))).trans rfl
    · have h0 := tag 0 (by omega)
      show ((List.range 1).map fun i ↦ ((st.data.dmem.get? (fr m0 960 + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum = 0
      rw [List.range_one, List.map_singleton, List.sum_singleton, h0]
      rfl
  · obtain ⟨g1, g2, g3, -⟩ := G.regs
    obtain ⟨w1, -⟩ := G.words
    have w1 : WordAt st1.data.dmem (fr m0 960) 8 0 := w1
    have f1 : FrSame m0 [(240, 248), (272, 280), (960, 968)] st.data.dmem st1.data.dmem := G.frame.mono rfl
    have F1 : FsAt st1.data.dmem (fr m0 960) sp := ProverAsm.Transcript.X64Tier.FsAt.retag hF hg (fun i hi ↦ by rw [w1.byte hi]; simp) fun i h8 hi ↦ by
      rw [← fr_add]
      exact f1 _ (by omega) fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    refine duplex_step H hdu (by show 296 + _ + _ ≤ _; omega) hk G.pc.1 G.reach Ro.round.1 Ro.round.2 (g2.trans (fp_eval H rfl 928)) (g3.trans (fp_eval H rfl 960)) F1 fun st2 hk2 A hb hf ↦ ?_
    exact cont st2 (A.pc.trans G.pc.2) hk2 ((A.regs .rbx rfl).trans g1) hb hf ((f1.trans A.frame).mono rfl) (fun b hb q hq ↦ (A.blocks b hb q hq).trans (G.held H h rfl b hb q hq)) A.reach

/-- **The array and the addresses** before the loop, or `malloc` refuses. -/
theorem setup (hmal : MallocSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (hpl : Placed peCode k)
    (null : ∀ st', st'.pc = Kraken.label! handleL → reg st'.data .rdi = 8#64 → Host.refuses → AnsweredVia s0 "malloc" (Host.addrOf (k + 4875)) (· = 0) (fun _ _ ↦ True) st' → R st')
    (hpc : st.pc = Host.addrOf (k + 4873)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' ((L.pow, 72) :: own) st.data) (hs : Reaches s0 st) (G0 : Given m0 own L zp zl st.data.dmem) (r1 : reg st.data .rbx = L.spans)
    (w1 : WordAt st.data.dmem (fr m0 304) 8 L.pow.toNat) (w2 : WordAt st.data.dmem (fr m0 312) 8 3) (hP : EsAt st.data.dmem L.pow [L.w 0, L.w 1, L.w 2])
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (arr : BitVec 64), st'.pc = Host.addrOf (k + 4935) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' ((arr, 576) :: (L.pow, 72) :: own) st'.data → MallocAligned 576 arr → Src m0 ((L.pow, 72) :: own) L st'.data.dmem →
      WordAt st'.data.dmem (fr m0 80) 8 arr.toNat → reg st'.data .rbx = L.spans → reg st'.data .rdi = L.pow → reg st'.data .r13 = fr m0 1344 → reg st'.data .r12 = fr m0 848 → reg st'.data .r15 = BitVec.ofNat 64 0 →
      FrSame m0 preW st.data.dmem st'.data.dmem → OwnSame ((L.pow, 72) :: own) st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine go H hpl h okArr [gotAddr "malloc", L.spans] 0 (by decide) rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H h (by decide)) (List.pairwise_singleton _ _) (.inl rfl) hs ⟨r1, trivial⟩ ⟨got_word H h (by decide), trivial⟩ rfl ⟨rfl, trivial⟩
    trivial trivial ⟨rfl, trivial⟩ (by decide) ⟨fun st1 G hk ↦ ?_, trivial⟩
  obtain ⟨g1, g2, -⟩ := G.regs
  have f1 : FrSame m0 [] st.data.dmem st1.data.dmem := G.frame.mono rfl
  refine malloc_step H (n := 576) hmal hSr hk G.pc.1 (congrArg BitVec.toNat g2) (by omega) G.reach fun st2 σ2 own' hc hk2 A ↦ ?_
  have o2 : OwnSame ((L.pow, 72) :: own) st.data.dmem st2.data.dmem := fun b hb q hq ↦ (A.blocks b hb q hq).trans (G.held H h rfl b hb q hq)
  have f2 : FrSame m0 [] st.data.dmem st2.data.dmem := (f1.trans A.frame).mono rfl
  have G2 := G0.keep f2 (fun b hb ↦ o2 b (List.mem_cons_of_mem _ hb)) (fun b hb ↦ (own_live h (List.mem_cons_of_mem _ hb)).2.1) rfl
  have e0 := (A.regs .rbx rfl).trans g1
  have v1 : WordAt st2.data.dmem (fr m0 312) 8 3 := f2.word rfl (by omega) w2
  have v2 : WordAt st2.data.dmem (fr m0 304) 8 L.pow.toNat := f2.word rfl (by omega) w1
  refine go H hpl hk2 okPre [L.spans, reg st2.data .rax, L.P 0, L.pow, L.P 1, L.P 2] 0 (by decide) rfl (A.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) (s0 := st2) (.refl _) ⟨e0, rfl, trivial⟩
    ⟨(G2.sides 0 (by omega)).2, v1, (G2.sides 0 (by omega)).1, v2, (G2.sides 1 (by omega)).2, (G2.sides 1 (by omega)).1, (G2.sides 2 (by omega)).2, (G2.sides 2 (by omega)).1, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ (by decide)
    ⟨fun st3 G3 hk3 ↦ ?_, fun st3 G3 hk3 ↦ ?_, trivial⟩
  · have hz : reg st2.data .rax = 0 := (isZ_iff G3.conds.1).mp rfl
    refine .done _ (null st3 G3.pc.1 G3.regs.1 (hc.resolve_right fun h ↦ h.1 hz).2.2 ?_)
    have := A.answered (· = 0) hz st3 G3.reach
    rwa [G.pc.2] at this
  · have hz : reg st2.data .rax ≠ 0 := fun hz ↦ absurd ((isZ_iff G3.conds.1).mpr hz) (by decide)
    obtain ⟨-, hal, rfl⟩ := hc.resolve_left fun hx ↦ hz hx.1
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := G3.regs
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, -⟩ := G3.words
    have f3 : FrSame m0 preW st2.data.dmem st3.data.dmem := G3.frame.mono rfl
    have o3 := G3.held H hk2 rfl
    have G4 := G2.keep f3 (fun b hb ↦ o3 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) (fun b hb ↦ (own_live h (List.mem_cons_of_mem _ hb)).2.1) rfl
    have o4 : OwnSame ((L.pow, 72) :: own) st.data.dmem st3.data.dmem := fun b hb q hq ↦ (o3 b (List.mem_cons_of_mem _ hb) q hq).trans (o2 b hb q hq)
    refine cont st3 σ2 _ G3.pc hk3 hal ?_ x2 b1 b2 (b3.trans (fp_eval H rfl 1344)) (b4.trans (fp_eval H rfl 848)) b5 ((f2.trans f3).mono rfl) o4 (A.reach.trans G3.reach)
    exact
      { lens := fun o ho ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl
          exacts [x4, x1, x8]
        three := x5, cols := G4.cols, p0 := x3, p1 := x6, p2 := x9, pow0 := x11
        pow1 := Eq.mp (congrArg (fun v : BitVec 64 ↦ WordAt st3.data.dmem (fr m0 472) 8 v.toNat) (bv_add64 _ _)) x7
        pow2 := Eq.mp (congrArg (fun v : BitVec 64 ↦ WordAt st3.data.dmem (fr m0 1256) 8 v.toNat) (bv_add64 _ _)) x10
        spanp := G4.spanp, slices := G4.slices, taus := G4.taus, spans := ⟨List.mem_cons_of_mem _ G4.spans.1, G4.spans.2⟩
        powers := ⟨List.mem_cons_self, ProverAsm.Bus.X64.Sret.esAt_congr hP fun i hi ↦ o4 _ List.mem_cons_self _ (inRange_lt' hi)⟩
        arrays := fun l hl ↦ let ⟨b, hb, h⟩ := G4.arrays l hl; ⟨b, List.mem_cons_of_mem _ hb, h⟩
        forms := fun l hl t ht ↦ by
          obtain ⟨cp, pp, hF, h1, h2⟩ := G4.forms l hl t ht
          exact ⟨cp, pp, hF, h1.imp id fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩, h2.imp id fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩⟩ }

/-- **From the loop's end to the call**: the powers are freed. -/
theorem finish (hfree : FreeSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (hpl : Placed peCode k) (hpc : st.pc = Host.addrOf (k + 5274)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (hs : Reaches s0 st)
    {pow arr spans : BitVec 64} (hb : (pow, 72) ∈ own) (r1 : reg st.data .r14 = arr) (r2 : reg st.data .rdi = pow) (r3 : reg st.data .rbx = spans) (w1 : WordAt st.data.dmem (fr m0 296) 8 3)
    (w2 : WordAt st.data.dmem (fr m0 512) 8 zp.toNat) (w3 : WordAt st.data.dmem (fr m0 520) 8 (BitVec.ofNat 64 zl).toNat)
    (cont : ∀ (st' : MachineState) (σ'' : RtState), st'.pc = Kraken.label! proveL → retOf st'.data = Host.addrOf (k + 5290) → KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ'' lines' (own.filter (· ∉ [(pow, 72)])) st'.data →
      reg st'.data .r14 = arr → reg st'.data .rsi = arr → reg st'.data .rdi = fr m0 1712 → reg st'.data .rdx = zp → reg st'.data .rcx = BitVec.ofNat 64 zl → reg st'.data .r8 = fr m0 960 →
      FrSame m0 [(1344, 1368)] st.data.dmem st'.data.dmem → OwnSame (own.filter (· ∉ [(pow, 72)])) st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine go H hpl h okEnd (arr :: pow :: spans :: List.replicate 19 0 ++ [gotAddr "free"]) 0 (by decide) rfl hpc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H h sym_free) (List.pairwise_singleton _ _) (.inl rfl) hs ⟨r1, r2, r3, trivial⟩
    ⟨w1, got_word H h sym_free, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ (by decide) ⟨fun st1 G hk ↦ ?_, trivial⟩
  obtain ⟨g1, g2, g3, -⟩ := G.regs
  have f1 : FrSame m0 [(1344, 1368)] st.data.dmem st1.data.dmem := G.frame.mono rfl
  refine free_step H hfree hSr hk hb G.pc.1 g3 G.reach fun st2 σ2 hk2 A ↦ ?_
  have f2 : FrSame m0 [(1344, 1368)] st.data.dmem st2.data.dmem := (f1.trans A.frame).mono rfl
  have v1 : WordAt st2.data.dmem (fr m0 512) 8 zp.toNat := f2.word rfl (by omega) w2
  have v2 : WordAt st2.data.dmem (fr m0 520) 8 (BitVec.ofNat 64 zl).toNat := f2.word rfl (by omega) w3
  refine go H hpl hk2 okCall [arr, 0, spans, zp, BitVec.ofNat 64 zl] 0 (by decide) rfl (A.pc.trans G.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) A.reach ⟨(A.regs .r14 rfl).trans g1, (A.regs .rbx rfl).trans g2, trivial⟩
    ⟨v1, v2, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial⟩ (by decide) ⟨fun st3 G3 hk3 ↦ ?_, trivial⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := G3.regs
  exact cont st3 σ2 G3.pc.1 G3.pc.2 hk3 c1 c4 (c3.trans (fp_eval H rfl 1712)) c5 c6 (c7.trans (fp_eval H rfl 960)) ((f2.trans G3.frame).mono rfl)
    (fun b hb q hq ↦ (G3.held H hk2 rfl b hb q hq).trans ((A.blocks b hb q hq).trans (G.held H h rfl b (List.mem_filter.mp hb).1 q hq))) G3.reach

/-- **The stretch**, from the bus's return to the call of the table sumcheck. -/
theorem run (X : Libs rt Sr) (hmal : MallocSpec rt Sr) (hpw : PowersSpec rt Sr) (hdu : DuplexSpec) (hSr : Sr + 2888 + 112 ≤ S) (h296 : 296 ≤ Sr) (hpl : Placed peCode k) (Ro : RunRo S σ T pool wp tb cell sc blocks rw m0) (N : Nums L)
    (null : ∀ st', st'.pc = Kraken.label! handleL → reg st'.data .rdi = 8#64 → Host.refuses → AnsweredVia s0 "malloc" (Host.addrOf (k + 4875)) (· = 0) (fun _ _ ↦ True) st' → R st')
    (stop : ∀ l ∈ [powersLabel, scaledLabel, coreReserveSym], ∀ c st', Reaches s0 c → c.pc = Kraken.label! l → Reaches c st' → Runtime.AllocAbort st' → R st')
    (hpc : st.pc = Host.addrOf (k + 4854)) (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (hs : Reaches s0 st) (G0 : Given m0 own L zp zl st.data.dmem) (r1 : reg st.data .rbx = L.spans)
    (hF : FsAt st.data.dmem (fr m0 960) sp) (hg : sp.ground = none) (hw : LeanVM.Protocol.Verifier.powers (challengeOf (duplexed sp).state) 3 = [L.w 0, L.w 1, L.w 2])
    (done : ∀ (st' : MachineState) (σ'' : RtState) (arr : BitVec 64) (g : Nat → Bufs3) (L' : LoopIn), (∃ q, L' = { L with pow := q }) → st'.pc = Kraken.label! proveL → retOf st'.data = Host.addrOf (k + 5290) → KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ'' lines' ((arr, 576) :: (inputBlocks L' g 6 ++ own)) st'.data →
      MallocAligned 576 arr → Done L' arr g 6 st'.data.dmem → reg st'.data .r14 = arr → reg st'.data .rsi = arr → reg st'.data .rdi = fr m0 1712 → reg st'.data .rdx = zp → reg st'.data .rcx = BitVec.ofNat 64 zl → reg st'.data .r8 = fr m0 960 →
      FsAt st'.data.dmem (fr m0 960) (duplexed sp) → FrSame m0 runW st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem → Reaches s0 st' → R st') : Eventually (step1 Host.exe) R st := by
  have wrap : ∀ b ∈ own, NoWrap b.1 b.2 := fun b hb ↦ (own_live h hb).2.1
  refine draw H hdu hSr h296 hpl Ro hpc h hs hF hg r1 fun st1 h1 hk1 a1 b1 F1 f1 o1 re1 ↦ ?_
  have G1 := G0.keep f1 o1 wrap rfl
  refine go H hpl hk1 okPow [L.spans] 0 (by decide) rfl h1 (fun _ hr ↦ absurd hr List.not_mem_nil) List.Pairwise.nil (.inl rfl) re1 ⟨a1, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial⟩ (by decide) ⟨fun st2 K2 hk2 ↦ ?_, trivial⟩
  obtain ⟨g1, g2, g3, g4, -⟩ := K2.regs
  have f2 : FrSame m0 [] st1.data.dmem st2.data.dmem := K2.frame.mono rfl
  have o2 := K2.held H hk1 rfl
  have hx : EsAt st2.data.dmem (fr m0 928) [challengeOf (duplexed sp).state] := ⟨(frame_range H (o := 928) (n := 24) (by omega) (by omega)).1, by
    rw [List.flatMap_singleton]
    refine bytesAt_same b1 fun i hi ↦ ?_
    rw [ProverAsm.Bus.X64.ProductsInto.E.toBytes_length] at hi
    rw [← fr_add]
    exact f2 _ (by omega) fun _ hr ↦ absurd hr List.not_mem_nil⟩
  refine powers_step H hpw hSr hk2 K2.pc.1 K2.reach (stop powersLabel List.mem_cons_self st2 · K2.reach K2.pc.1) Ro.powers.1 Ro.powers.2.1 Ro.powers.2.2 (g2.trans (fp_eval H rfl 296)) (g3.trans (fp_eval H rfl 928)) g4 hx fun st3 σ3 p hk3 A3 c1 c2 c3 hE ↦ ?_
  rw [hw] at hE
  let L' : LoopIn := { L with pow := p }
  have N' : Nums L' := ⟨N.size, N.pos, N.span, N.cols, N.tau⟩
  have f23 : FrSame m0 [(296, 320)] st1.data.dmem st3.data.dmem := (f2.trans A3.frame).mono rfl
  have o23 : OwnSame own st1.data.dmem st3.data.dmem := fun b hb q hq ↦ (A3.blocks b hb q hq).trans (o2 b hb q hq)
  have G3 : Given m0 own L zp zl st3.data.dmem := G1.keep f23 o23 wrap rfl
  have G3' : Given m0 own L' zp zl st3.data.dmem := ⟨G3.sides, G3.point, G3.cols, G3.spanp, G3.slices, G3.taus, G3.spans, G3.arrays, G3.forms⟩
  refine setup H (L := L') hmal hSr hpl null (A3.pc.trans K2.pc.2) hk3 A3.reach G3' ((A3.regs .rbx rfl).trans g1) c2 c3 hE fun st4 σ4 arr h4 hk4 hal Z4 w4 d1 d2 d3 d4 d5 f4 o4 re4 ↦ ?_
  have G4 := G3'.keep f4 (fun b hb ↦ o4 b (List.mem_cons_of_mem _ hb)) wrap rfl
  refine loop H (base := (p, 72) :: own) (L := L') (arr := arr) X hSr hpl Ro.scaled N' (fun l hl ↦ stop l (List.mem_cons_of_mem _ hl)) (d0 := st4.data.dmem) (fun st5 σ5 g h5 hk5 D5 e1 e2 e3 f5 o5 re5 ↦ ?_) 5 0 (fun _ ↦ ⟨0, 0, 0⟩) σ4 st4 rfl h4 hk4 re4 Z4 w4 (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) d1 d2 d3 d4 d5
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  have G5 := G4.keep f5 (fun b hb ↦ o5 b (List.mem_cons_of_mem _ hb)) wrap rfl
  have nd := own_nodup hk5
  have hmem : (p, 72) ∈ (arr, 576) :: (inputBlocks L' g 6 ++ (p, 72) :: own) := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have ef : ((arr, 576) :: (inputBlocks L' g 6 ++ (p, 72) :: own)).filter (· ∉ [(p, 72)]) = (arr, 576) :: (inputBlocks L' g 6 ++ own) := filter_mid (L := (arr, 576) :: inputBlocks L' g 6) (P := [(p, 72)]) nd
  refine finish H X.free hSr hpl h5 hk5 re5 hmem e1 e3 e2 (f5.word rfl (by omega) (f4.word rfl (by omega) c1)) G5.point.1 G5.point.2 fun st6 σ6 h6 h6' hk6 i1 i2 i3 i4 i5 i6 f6 o6 re6 ↦ .done _ ?_
  rw [ef] at hk6 o6
  have f26 : FrSame m0 [(72, 96), (104, 120), (136, 144), (160, 168), (192, 200), (224, 240), (288, 392), (456, 480), (816, 824), (848, 872), (920, 928), (1256, 1264), (1344, 1416), (1680, 1696), (1712, 1784)] st1.data.dmem st6.data.dmem := (f23.trans (f4.trans (f5.trans f6))).mono rfl
  refine done st6 σ6 arr g L' ⟨p, rfl⟩ h6 h6' hk6 hal (fun j hj ↦ ?_) i1 i2 i3 i4 i5 i6 ?_ ((f1.trans f26).mono rfl) (fun b hb q hq ↦ ?_) re6
  · obtain ⟨Ej, Dj⟩ := D5 j hj
    refine ⟨Ej.keep fun i _ hi ↦ o6 _ List.mem_cons_self _ (inRange_lt' (by simp only; omega)), Dj.keep fun b hb ↦ o6 b (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))⟩
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by rw [← (sum_size N' hj 2 (by omega)).1]; exact hb⟩
  · obtain ⟨B, hB, hat⟩ := F1
    refine ⟨B, hB, bytesAt_same hat fun i hi ↦ ?_⟩
    have hl := ProverAsm.Transcript.X64Tier.stateBytes_length hB
    rw [hl] at hi
    exact f26.byte (o := 960) (n := 240) rfl (by omega) hi
  · exact (o6 b (List.mem_cons_of_mem _ (List.mem_append_right _ hb)) q hq).trans ((o5 b (List.mem_cons_of_mem _ hb) q hq).trans ((o4 b (List.mem_cons_of_mem _ hb) q hq).trans ((o23 b hb q hq).trans (o1 b hb q hq))))

end

#guard_axioms run

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
