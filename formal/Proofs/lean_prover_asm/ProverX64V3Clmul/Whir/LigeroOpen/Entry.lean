module

public import ProverX64V3Clmul.Whir.LigeroOpen.EntryCuts
import all ProverX64V3Clmul.Whir.LigeroOpen.EntryCuts
public import ProverX64V3Clmul.Whir.LigeroOpen.Groups
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Enter
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: from the entry to the call of `rows`

`to_rows`: the opened leaves' positions are in a new list, and the code is at the call of `AdditiveNttF64::rows`.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open (Has GroupPositionsSpec PositionsPre ListPost OpenArgs witnessBytes)
open ProverAsm.Statement.Commit (cutOf UsizeAt)
open ProverAsm.Statement.Commit.X64 (Regions)

set_option Elab.async false

@[expose] public section

/-- The cut tree of the commitment. -/
def treeO (a : OpenArgs) : ProverAsm.Model.Merkle.CutTree := ⟨2 ^ a.N, cutOf a.N, fun j q ↦ ProverAsm.Statement.Commit.treeNode a.N a.word j q⟩

/-- The call's view with the positions' block at `pb`, before the rows are there. -/
def posV (a : OpenArgs) (r pb : BitVec 64) (pc : Nat) : Vw := ⟨a, r, pb, pc, 0, 0, (treeO a).groupPositions a.qs⟩

/-- **What the walk to the call of `rows` finds.** -/
structure E0 [Kraken.Labels] (x : Fx) (a : OpenArgs) (r : BitVec 64) : Prop where
  ok : Ok x
  F : x.F = 656
  gv : x.gv = []
  hp : Hp x [] x.m0
  gots : ∀ l ∈ ["malloc", "free", "memcpy"], In x.Rd (gotAddr l) 8 ∧ ∀ i < 8, x.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) = some (NativeRustcX64.Sym.byteOf (Kraken.Labels.label! l).toBitVec i)
  w : In x.Rd a.w witnessBytes
  q : ∀ q, InRange a.q (8 * a.qs.length) q → x.Rd q
  qr : ProverAsm.Statement.Whir.UsizesAt x.m0.dmem a.q a.qs
  qgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange a.q (8 * a.qs.length) (gotAddr l + BitVec.ofNat 64 i)
  some : 0 < a.qs.length
  rows : ∀ q ∈ a.qs, q < 2 ^ 63
  few : a.qs.length * 2 ^ cutOf a.N < 2 ^ 51
  cut : WordAt x.m0.dmem (a.w + BitVec.ofNat 64 144) 8 (cutOf a.N)
  rdi : reg x.m0 .rdi = r
  rsi : reg x.m0 .rsi = a.w
  rdx : reg x.m0 .rdx = a.q
  rcx : (reg x.m0 .rcx).toNat = a.qs.length

/-- The ghosts that stay from the entry on. -/
structure Ge [Kraken.Labels] (a : OpenArgs) (r : BitVec 64) (g : Nat → BitVec 64) : Prop where
  g2 : g 2 = BitVec.ofNat 64 a.qs.length
  g3 : g 3 = a.q
  g4 : g 4 = a.w
  g5 : g 5 = r
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = gotAddr "free"
  g20 : g 20 = gotAddr "memcpy"
  g28 : g 28 = BitVec.ofNat 64 (cutOf a.N)

/-- The positions are there. -/
structure F16 [Kraken.Labels] (v : Vw) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Ge v.a v.r g where
  g22 : g 22 = v.pb
  g23 : g 23 = BitVec.ofNat 64 v.pc
  g24 : g 24 = BitVec.ofNat 64 v.ps.length
  blk : Blk [v.pos] d.dmem
  al : v.pb.toNat % 8 = 0

end

public section

local notation "Ev" => Eventually (step1 Host.exe)

theorem sym0 : (Commit.CutTreeGroupPositions.entryLabel : Label) = "_RNvMs1_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB5_7CutTree15group_positions" := by decide +kernel

section
variable [Host] {x : Fx} {a : OpenArgs} {r : BitVec 64} {k : Nat} {g : Nat → BitVec 64} {st : MachineState} (e : E0 x a r)
include e

theorem Ge.regs (h : Ge a r g) {d : MachineData} {new : List (BitVec 64 × Nat)} (hp : Hp x new d) {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {al : List (Sym × Nat × Int)} :
    Regs x (L.cut i [] [] [] regs words [] al ret) new g :=
  (L.cut_shape _ _ _ _ _ _ _ _ _).good e.F.symm (by decide) e.ok hp ⟨by show In x.Rd (g 18) 8; rw [h.g18]; exact (e.gots _ (by decide)).1, by show In x.Rd (g 19) 8; rw [h.g19]; exact (e.gots _ (by decide)).1,
    by show In x.Rd (g 20) 8; rw [h.g20]; exact (e.gots _ (by decide)).1, trivial⟩ trivial trivial .nil trivial

/-- **The entry is at `c0`.** -/
theorem enter : ∃ g, HAt x k c0 [] (fun g _ ↦ Ge a r g) g ⟨x.m0, Host.addrOf k⟩ := by
  obtain ⟨G, hG⟩ : ∃ G : Nat → BitVec 64, G = fun j ↦ if j = 18 then gotAddr "malloc" else if j = 19 then gotAddr "free" else if j = 20 then gotAddr "memcpy" else BitVec.ofNat 64 (cutOf a.N) := ⟨_, rfl⟩
  have hof : ∀ (r : Reg64) {n : Nat}, (reg x.m0 r).toNat = n → reg x.m0 r = BitVec.ofNat 64 n := fun r n h ↦ by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have f : Ge a r (g0 x G) :=
    { g2 := hof .rcx e.rcx, g3 := e.rdx, g4 := e.rsi, g5 := e.rdi, g18 := by rw [hG]; rfl, g19 := by rw [hG]; rfl, g20 := by rw [hG]; rfl, g28 := by rw [hG]; rfl }
  have hp := e.hp
  have hR : Regs x c0 [] (g0 x G) := (Le.cut_shape _ _ _ _ _ _ _ _ _).good e.F.symm (by decide) e.ok hp ⟨by show In x.Rd (g0 x G 18) 8; rw [f.g18]; exact (e.gots _ (by decide)).1,
    by show In x.Rd (g0 x G 19) 8; rw [f.g19]; exact (e.gots _ (by decide)).1, by show In x.Rd (g0 x G 20) 8; rw [f.g20]; exact (e.gots _ (by decide)).1, by show In x.Rd (g0 x G 4) 176; rw [f.g4]; exact e.w, trivial⟩ trivial trivial .nil trivial
  have hg := e.gv
  have hc : cutOf a.N < 64 := by unfold cutOf; split <;> decide
  have got : ∀ (l : Label), l ∈ ["malloc", "free", "memcpy"] → ∀ {b : BitVec 64}, b = gotAddr l → ∀ i < 8, x.m0.dmem.get? (b + BitVec.ofNat 64 (0 + i)) = some (NativeRustcX64.Sym.byteOf (Kraken.Labels.label! l).toBitVec i) := fun l hl b hb i hi ↦ by
    rw [hb, Nat.zero_add]; exact (e.gots l hl).2 i hi
  have h := HAt.enter (k := k) (A := c0) (P := fun g _ ↦ Ge a r g) (G := G) e.ok (by rw [hg]; exact hp) (by rw [hg]; exact hR) rfl rfl (by rw [e.F]; decide +kernel) (fun w hw ↦ ?_) (fun p hp ↦ ?_)
    (aliasOk ⟨alias0 rfl, trivial⟩) f
  · rw [hg] at h; exact ⟨_, h⟩
  · have hw : w ∈ [(⟨4, 144, 8, .var 28⟩ : Write), ⟨0, 656, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "free"⟩, ⟨3, 0, 8, .label "memcpy"⟩] := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · refine .inr fun i hi ↦ ?_
      show x.m0.dmem.get? (g0 x G 4 + BitVec.ofNat 64 (144 + i)) = some (NativeRustcX64.Sym.byteOf (g0 x G 28) i)
      have hi : i < 8 := hi
      rw [f.g4, f.g28, ← shift_add, e.cut.byte hi]
      unfold NativeRustcX64.Sym.byteOf
      rw [Nat.pow_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · exact .inl (by rw [e.F])
    · exact .inr (got "malloc" (by decide) f.g18)
    · exact .inr (got "free" (by decide) f.g19)
    · exact .inr (got "memcpy" (by decide) f.g20)
  · have hp : p ∈ L.labs := hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact f.g18
    · exact f.g19
    · exact f.g20

/-- **The call of `CutTree::group_positions`**, and the way to the call of `rows`. -/
theorem to_rows (hp : Placed code k) {Sr : Nat} (hgs : GroupPositionsSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : HAt x k c0 [] (fun g _ ↦ Ge a r g) g st) :
    Ev (fun st' ↦ (∃ pb pc g', HAt x k c26 (blks [(posV a r pb pc).pos]) (F16 (posV a r pb pc)) g' st') ∨ Runtime.AllocAbort st') st := by
  have f := h.p
  have hxo := e.ok
  have hc6 : cutOf a.N < 64 := by unfold cutOf; split <;> decide
  have hq0 := e.some
  have hnq : a.qs.length < 2 ^ 51 := by
    have := e.few
    have h1 : a.qs.length * 1 ≤ a.qs.length * 2 ^ cutOf a.N := Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
    omega
  refine h.at2.walk hp w0 (by exact ⟨rfl, trivial⟩) ⟨fun st1 hl ↦ ?_, trivial⟩
  have hS : Sr + x.F ≤ x.S := by rw [e.F]; exact hSr
  have hb0 : (c0.regions g)[0]? = some (g 17, 664) := rfl
  have hbE : (c0.envAt k g st.data).base 0 = g 17 := Env.base_eq hb0
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 288 := (hl.1.regs .rdi _ r0.2.1).trans (eval_ptr (env := c0.envAt k g st.data) hb0 288)
  have hrsi : (reg st1.data .rsi).toNat = cutOf a.N := by
    rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ r0.2.2.1, gv (E := c0.envAt k g st.data) f.g28, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrdx : reg st1.data .rdx = a.q := (hl.1.regs .rdx _ r0.2.2.2.1).trans f.g3
  have hrcx : (reg st1.data .rcx).toNat = a.qs.length := by
    rw [show reg st1.data .rcx = _ from hl.1.regs .rcx _ r0.2.2.2.2, gv (E := c0.envAt k g st.data) f.g2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsp := h.rsp hl.1 r0.1
  obtain ⟨hp1, hs1⟩ := h.leaf hxo hl.1 (lim := []) (by rw [e.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  obtain ⟨c1, c2⟩ := hxo.callee hsp hS hh hdf
  have hfr := fun q hq ↦ h.frame_rng hxo hsp hS (o := 288) (n := 24) (by decide) (by rw [e.F]; decide) (q := q) hq
  obtain ⟨rm, rR⟩ := h.frame_reg hxo hh hdf hsp hS (o := 288) (n := 24) (by decide) (by rw [e.F]; decide) (by decide)
  have hqb := fun q hq ↦ e.q q hq
  have hqw : NoWrap a.q (8 * a.qs.length) := e.qr.1
  have hqs : ProverAsm.Statement.Whir.UsizesAt st1.data.dmem a.q a.qs := ⟨hqw, fun i hi ↦ ProverAsm.Bus.X64.UsizeAt.of_eq (e.qr.2 i hi) fun j hj ↦ hp1.read hxo (hqb _ (by
    rw [show (ProverAsm.Statement.Commit.off a.q (8 * i) : BitVec 64) = a.q + BitVec.ofNat 64 (8 * i) from rfl, shift_add]; exact inRange_lt (by omega)))⟩
  obtain ⟨t, ht⟩ : ∃ t, t = treeO a := ⟨_, rfl⟩
  have hpre : PositionsPre x.rt Sr σr t.cut a.qs st1.data := by
    refine ⟨c1, c2, by rw [ht]; exact hc6, by rw [ht]; exact hrsi, hrcx, List.length_pos_iff.mp hq0, by rw [hrdx]; exact hqs, by rw [hrdi]; exact rm, ?_⟩
    rw [hrdi, hrdx]
    refine ⟨fun r hr ↦ ?_, List.pairwise_pair.mpr (ChunkWalk.apart_of (by show 0 < 24; decide) (by show 0 < 8 * a.qs.length; omega) fun i hi j hj e ↦ ?_)⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact rR.1 _ (List.mem_singleton_self _)
      · obtain rfl := List.mem_singleton.mp hr
        refine ⟨⟨hqw, ChunkWalk.apart_of (by show 0 < 8 * a.qs.length; omega) (by omega) fun i hi j hj e ↦ (hxo.rd _ (hqb _ (inRange_lt hi))).2 (.inl ?_)⟩, fun i hi ho ↦ (hxo.rd _ (hqb _ (inRange_lt hi))).1 (hh.own _ ho), fun l hl i hi hq ↦ ?_⟩
        · rw [e]; exact (hxo.low hsp hS).2 (inRange_lt hj)
        · exact E0.qgot ‹_› l hl i hi hq
    · exact (hxo.rd _ (hqb _ (inRange_lt hj))).2 (e ▸ (hfr _ (inRange_lt hi)).1)
  refine Eventually.bind (p := fun st2 ↦ (∃ pb pc g', HAt x k c16 (blks [(posV a r pb pc).pos]) (F16 (posV a r pb pc)) g' st2) ∨ Runtime.AllocAbort st2) ?_ fun st2 h2 ↦ ?_
  · refine (h.call hxo hl.1 (l := Commit.CutTreeGroupPositions.entryLabel) (by rw [sym0]; exact hl.2.2) (B := c16) (Stp := Runtime.AllocAbort) (Pc := fun m ↦ m = st1.data) (Qc := fun m m' ↦ m = st1.data ∧ ListPost x.rt Sr σr (t.groupPositions a.qs) m m')
      (fun m hm ↦ by subst hm; exact (hgs σr t a.qs e.rows (by rw [ht]; exact e.few) _ hpre).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, rfl, h3⟩) rfl rfl (σ := []) (res := []) (resM := m0) (lim := []) (clim := [(0, 288, 312)]) (e.F.symm ▸ e0)
      (fun _ h ↦ h) h.regs (W := InRange (g 17 + BitVec.ofNat 64 288) 24) (fun q hq ↦ .inl (hfr q hq).2.2) (P' := fun new g' d ↦ ∃ pb pc, new = blks [(posV a r pb pc).pos] ∧ F16 (posV a r pb pc) g' d) fun d2 hq ↦ ?_).mono
      fun st2 h2 ↦ h2.imp_left fun ⟨_, h2⟩ ↦ by
        obtain ⟨pb, pc, rfl, f2⟩ := h2.p
        exact ⟨pb, pc, _, h2.imp fun _ ↦ f2⟩
    obtain ⟨σ', pb, pc, hpost, hng, hsw, hfresh, ⟨⟨cap, hc0, hc8, hc16, hle, -, -, hal⟩, hus⟩, hcap, hdf'⟩ := hq.2
    rw [hrdi] at hpost hc0 hc8 hc16 hcap
    have hcc : cap = pc := by exact (ProverAsm.Bus.X64.wordAt_of_usizeAt hc0).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt hcap).2
    subst hcc
    have hE := Eff.gain hxo hsp hS hh hdf hpost hng hsw (fun c hc ↦ by obtain rfl := List.mem_singleton.mp hc; exact hfresh) (fun q hq ↦ .inl (hfr q hq).1) hdf'
    have hps : (posV a r pb cap).ps = t.groupPositions a.qs := by rw [ht]; rfl
    refine ⟨_, hE, ?_⟩
    have w : ∀ {o n : Nat}, UsizeAt d2.dmem (g 17 + BitVec.ofNat 64 o) n → word d2.dmem ((c0.envAt k g st.data).base 0 + BitVec.ofNat 64 o) = BitVec.ofNat 64 n := fun {o n} h ↦ by
      rw [hbE]; exact word_at (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt h)
    have e23 : gC [] [] m0 (c0.envAt k g st.data) d2 23 = BitVec.ofNat 64 cap := w hc0
    have e22 : gC [] [] m0 (c0.envAt k g st.data) d2 22 = pb := (w (o := 296) (by have := hc8; unfold ProverAsm.Statement.Commit.off at this; rwa [shift_add] at this)).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    have e24 : gC [] [] m0 (c0.envAt k g st.data) d2 24 = BitVec.ofNat 64 (posV a r pb cap).ps.length := by rw [hps]; exact w (o := 304) (by have := hc16; unfold ProverAsm.Statement.Commit.off at this; rwa [shift_add] at this)
    have hF : F16 (posV a r pb cap) (gC [] [] m0 (c0.envAt k g st.data) d2) d2 :=
      { g2 := f.g2, g3 := f.g3, g4 := f.g4, g5 := f.g5, g18 := f.g18, g19 := f.g19, g20 := f.g20, g28 := f.g28, g22 := e22, g23 := e23, g24 := e24, al := hal
        blk := by
          refine ⟨List.nodup_singleton _, fun o ho ↦ ?_⟩
          obtain rfl := List.mem_singleton.mp ho
          refine ⟨by rw [hps]; exact Nat.mul_le_mul_left 8 hle, ?_⟩
          show Has (posV a r pb cap).ps.length (posV a r pb cap).p pb d2
          unfold Vw.p
          rw [hps]
          exact Open.usizesAt_has hus }
    exact ⟨hF.toGe.regs e hE.hp, fun _ h ↦ absurd h List.not_mem_nil, fun _ ↦ ⟨pb, cap, rfl, hF⟩⟩
  · rcases h2 with ⟨pb, pc, g2, h2⟩ | h2
    swap
    · exact .done _ (.inr h2)
    have f2 := h2.p
    refine h2.at2.walk hp w16 (by exact ⟨trivial, trivial⟩) ⟨fun st3 hl ↦ .done _ (.inl ⟨pb, pc, _, h2.to hxo (P' := F16 (posV a r pb pc)) (fun _ _ h hp ↦ ⟨h.toGe.regs e hp, fun _ h ↦ absurd h List.not_mem_nil⟩) e.F hl e16 fun _ hs ↦ ?_⟩), trivial⟩
    exact { g2 := f2.g2, g3 := f2.g3, g4 := f2.g4, g5 := f2.g5, g18 := f2.g18, g19 := f2.g19, g20 := f2.g20, g28 := f2.g28, g22 := f2.g22, g23 := f2.g23, g24 := f2.g24, al := f2.al
            blk := f2.blk.keep hs (fun _ ho ↦ mem_blks ho) fun o ho q hq hW ↦ noW hW }

end

end

#guard_axioms to_rows

end ProverX64V3Clmul.Whir.LigeroOpen
