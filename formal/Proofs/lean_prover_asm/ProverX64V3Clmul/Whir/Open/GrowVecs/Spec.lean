module

public import ProverX64V3Clmul.Whir.Open.GrowVecs.Edges
public import ProverX64V3Clmul.Whir.Open.GrowStd.Spec
public import ProverX64V3Clmul.Runtime.GrowOneAbort
import all ProverX64V3Clmul.Whir.Open.GrowVecs.Checks
import ProverAsm.Heavy

/-!
# `RawVec<Vec<u8>>::grow_one` meets its contract

- `GrowVecsSpec`: for a list whose new layout is right (`GrowFits`) a run returns with the list grown (`GrownVec`), or ends at a refused allocation.
- `s0`: the entry to the return of `finish_grow`, whose contract is a hypothesis. `sR`: the end. `grow_vecs_spec`.
-/

namespace ProverX64V3Clmul.Whir.Open.GrowVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Runtime.VecVecU8GrowOne (code entryLabel)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort GrowFits)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Statement.Commit.X64 (Regions InRegions OffStack)
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverAsm.Statement.RawVec (RawVecAt GrowOnePreFor)
open ProverX64V3Clmul.Whir.Open.GrowStd (FinSpec FinPre FinPost)

set_option Elab.async false

@[expose] public section

/-- **The contract of `RawVec<Vec<u8>>::grow_one`**: twice the capacity, at least 4, every old element kept. Conditions not shown together: no example state meets the whole entry. -/
def GrowVecsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAbort (Kraken.label! entryLabel) (fun m ↦ GrowOnePreFor 24 rt S σ h m ∧ GrowFits 24 h) (GrownVec 24 8 rt S σ h (· = max (2 * h.cap.toNat) 4) h.cap.toNat)

/-- The call at `m`. -/
def fx [Host] (rt : Runtime) (σ : RtState) (m : MachineData) (S : Nat) (h : VecHdr) : Fx := { Fx.of rt σ m S 64 [] [] [(reg m .rdi, 16)] with gv := h.block 24 }

/-- The new capacity. -/
def ncap (h : VecHdr) : Nat := max (2 * h.cap.toNat) 4

/-- What the callee is asked for. -/
def cx (h : VecHdr) : GrowStd.Cx := ⟨8, 24 * ncap h, 24 * h.cap.toNat, h.ptr, h.block 24⟩

/-- **What the call finds.** -/
structure Ok' [Host] (x : Fx) (h : VecHdr) (a : BitVec 64) : Prop where
  ok : Ok x
  F : x.F = 64
  gv : x.gv = h.block 24
  wa : In x.Wr a 16
  hdr : RawVecAt x.m0.dmem a h
  fit : 24 * ncap h + 8 ≤ 2 ^ 63

/-- After `finish_grow`: the refusal, or the new block. -/
structure FR [Host] (x : Fx) (h : VecHdr) (a : BitVec 64) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g5 : g 5 = a
  g19 : g 19 = BitVec.ofNat 64 (ncap h)
  ans : (g 20 = 1 ∧ g 21 = 8 ∧ Host.refuses) ∨ (g 20 = 0 ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧ new = [(g 21, 24 * ncap h)] ∧
    ∀ i < 24 * h.cap.toNat, d.dmem.get? (g 21 + BitVec.ofNat 64 i) = x.m0.dmem.get? (h.ptr + BitVec.ofNat 64 i))

end

public section

section
variable [Host] {x : Fx} {h : VecHdr} {a : BitVec 64} {k : Nat} {g : Nat → BitVec 64} {st : MachineState} {new : List (BitVec 64 × Nat)}

theorem reg0 (hv : Ok' x h a) (g5 : g 5 = a) {d : MachineData} (hp : Hp x new d) : HeapWalk.Regs x c0 new g :=
  (L0.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp trivial trivial ⟨.inl (by show In x.Wr (g 5) 16; rw [g5]; exact hv.wa), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩

theorem regR (hv : Ok' x h a) (g5 : g 5 = a) {d : MachineData} (hp : Hp x new d) : HeapWalk.Regs x cR new g :=
  (L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp trivial trivial ⟨.inl (by show In x.Wr (g 5) 16; rw [g5]; exact hv.wa), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩

theorem al0 {B : Cut2} (hB : B.aliases = [(.var 5, 1, 0)]) (hb : (B.regions g)[1]? = some (g 5, 16)) {d : MachineData} : AliasOk k B g d := by
  refine aliasOk ?_
  rw [hB]
  exact ⟨by
    show g 5 = (B.envAt k g d).base 1 + BitVec.ofInt 64 0
    rw [show (B.envAt k g d).base 1 = g 5 from Env.base_eq hb]; exact (BitVec.add_zero _).symm, trivial⟩

/-- **From the entry to the return of `finish_grow`.** -/
theorem s0 (hp : Placed code k) (hv : Ok' x h a) {Sf : Nat} (hfin : FinSpec x.rt Sf) (hS : Sf + 64 ≤ x.S) (g5 : g 5 = a) (hat : HAt x k c0 (h.block 24) (fun _ d ↦ d = x.m0) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ new' g', HAt x k cR new' (FR x h a new') g' st') st := by
  have hx := hv.ok
  have hfit := hv.fit
  have hS' : Sf + x.F ≤ x.S := by rw [hv.F]; exact hS
  have hnc : h.cap.toNat ≤ ncap h ∧ 4 ≤ ncap h ∧ (2 * h.cap.toNat = ncap h ∨ ncap h = 4) := by unfold ncap; omega
  have hb1 : (c0.regions g)[1]? = some (g 5, 16) := rfl
  have hb0 : (c0.regions g)[0]? = some (g 17, 72) := rfl
  have hbE : (c0.envAt k g st.data).base 0 = g 17 := Env.base_eq hb0
  have hm0 : st.data = x.m0 := hat.p
  have c1 : (Sym.load 1 0 8).eval (c0.envAt k g st.data) = BitVec.ofNat 64 h.cap.toNat := (load_reg hb1).trans (by rw [g5, hm0, BitVec.add_zero]; exact num_eq hv.hdr.1.2)
  have c2 : (Sym.load 1 8 8).eval (c0.envAt k g st.data) = h.ptr := by
    refine (load_reg hb1).trans ?_
    rw [g5, hm0, show wordOf x.m0.dmem (a + BitVec.ofNat 64 8) 8 = h.ptr.toNat from hv.hdr.2.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have d1 : dS.eval (c0.envAt k g st.data) = BitVec.ofNat 64 (h.cap.toNat + h.cap.toNat) := nv_add c1 c1
  have n1 : nS.eval (c0.envAt k g st.data) = BitVec.ofNat 64 (ncap h) := by
    refine (nv_ite (nv_not (nv_lt d1 (nv_lit 5) (by omega) (by decide))) d1 (nv_lit 4)).trans (num_eq ?_)
    unfold ncap; split <;> omega
  refine hat.at2.walk hp w0 ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hp1, hs1⟩ := hat.leaf hx (lim := []) hl.1 (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  have hr := hat.rsp hl.1 r0a
  obtain ⟨p1, p2⟩ := hx.callee hr hS' hh hdf
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 16 := (hl.1.regs .rdi _ r0b).trans (eval_ptr (env := c0.envAt k g st.data) hb0 16)
  have hrsi : reg st1.data .rsi = h.cap := (hl.1.regs .rsi _ r0c).trans (c1.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))
  have hrdx : reg st1.data .rdx = h.ptr := (hl.1.regs .rdx _ r0d).trans c2
  have ha := fun z (hz : InRange (g 17 + BitVec.ofNat 64 16) 24 z) ↦ hat.frame_rng hx hr (Sg := Sf) hS' (o := 16) (n := 24) (by decide) (by rw [hv.F]; decide) hz
  obtain ⟨hmp, hrg⟩ := hat.frame_reg hx hh hdf hr (Sg := Sf) hS' (o := 16) (n := 24) (by decide) (by rw [hv.F]; decide) (by decide)
  have hoff : ∀ q, InRegions (h.block 24) q → (¬ x.Fr q ∧ ¬ x.Rd q) ∧ ¬ x.St q := fun q ⟨c, hc, hq⟩ ↦ by
    have := hx.base_off (hp1.byte hc hq).2
    exact ⟨⟨fun hf ↦ this.1 (.inl (hx.fr hf)), this.2⟩, this.1⟩
  have hpre : FinPre x.rt Sf σr (cx h) st1.data :=
    { rt := p1, rule := p2, r8 := hl.1.regs .r8 _ r0f, al := ⟨by show 0 < 8; decide, Nat.le_refl 8⟩
      size := ⟨24, ncap h, by decide, by omega, hl.1.regs .r9 _ r0g, (hl.1.regs .rcx _ r0e).trans n1, rfl⟩
      n := ⟨by show 8 ≤ 24 * ncap h; omega, hfit, by show 24 * h.cap.toNat ≤ 24 * ncap h; omega⟩
      out := by rw [hrdi]; exact hmp, reg_ := by rw [hrdi]; exact hrg
      old := by
        rw [hrsi, hrdx]
        rcases block_cases h 24 with ⟨e, hb⟩ | ⟨e, hb⟩
        · exact .inl ⟨e, hb, by show 24 * h.cap.toNat = 0; rw [e]; rfl⟩
        · exact .inr ⟨e, rfl, hb⟩
      live := fun c hc ↦ hh.mem_live hc
      off := fun q hq ↦ ⟨fun hs ↦ (hoff q hq).2 (.inl ((hx.low hr hS').2 hs)), fun hs ↦ (hoff q hq).2 (ha q (by rw [hrdi] at hs; exact hs)).1⟩ }
  refine (hat.call hx hl.1 hl.2.2 (B := cR) (Stp := fun _ ↦ False) (fun m hm ↦ (hfin σr (cx h) m hm).mono fun _ h ↦ .inl h) hpre rfl (σ := [(19, nS)]) (res := [])
    (resM := [(0, 16, 20), (0, 24, 21)]) (lim := []) (clim := [(0, 16, 40)]) (hv.F.symm ▸ e0) (kp := []) (fun _ h ↦ absurd h List.not_mem_nil)
    (hat.regs.onlyWr fun r b n hr hb ↦ ?_) (W := fun q ↦ InRange (g 17 + BitVec.ofNat 64 16) 24 q ∨ InRegions (h.block 24) q) (fun q hq ↦ ?_) (P' := fun new' ↦ FR x h a new') fun d2 hq ↦ ?_).mono
    fun st2 h2 ↦ by
      obtain ⟨new', h2⟩ := h2.resolve_right id
      exact ⟨new', _, h2⟩
  · obtain rfl : r = 1 := by simpa [c0, Lay.cut, L0] using hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb1.symm.trans hb))
    rw [g5]; exact hv.wa
  · rcases hq with hq | hq
    · exact .inl (ha q hq).2.2
    · obtain ⟨h1, h2⟩ := hoff q hq
      refine .inr ⟨h1.1, h1.2, fun j b n hj hbj hq' ↦ ?_⟩
      have hj : j = 1 ∨ 2 ≤ j := by omega
      rcases hj with rfl | hj
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb1.symm.trans hbj))
        obtain ⟨i, hi, rfl⟩ := exists_off (b := (g 5, 16)) hq'
        exact h2 (.inr (by rw [g5]; exact hv.wa.2.2 i hi))
      · rw [Cut.regions_get, List.getElem?_eq_none (by exact hj)] at hbj; cases hbj
  · obtain ⟨hdf', hq⟩ := hq
    rw [hrdi] at hq
    have g20 : ∀ {n : Nat}, WordAt d2.dmem (g 17 + BitVec.ofNat 64 16) 8 n → n < 2 ^ 64 → gC [(19, nS)] [] [(0, 16, 20), (0, 24, 21)] (c0.envAt k g st.data) d2 20 = BitVec.ofNat 64 n := fun hw hn ↦ by
      show word d2.dmem ((c0.envAt k g st.data).base 0 + BitVec.ofNat 64 16) = _
      rw [hbE]; exact word_at (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact hw)
    have g21 : ∀ {v : BitVec 64}, WordAt d2.dmem (g 17 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8) 8 v.toNat → gC [(19, nS)] [] [(0, 16, 20), (0, 24, 21)] (c0.envAt k g st.data) d2 21 = v := fun hw ↦ by
      show word d2.dmem ((c0.envAt k g st.data).base 0 + BitVec.ofNat 64 24) = _
      rw [hbE, ← shift_add _ 16 8]; exact word_at hw
    rcases hq with ⟨w0, w1, why, σ', hpost, hng, hlv⟩ | ⟨q, w0, w1, hq0, hal, hsw, hby⟩
    · have hE := Eff.gain (nw := []) hx hr hS' hh hdf hpost hng hlv (fun _ h ↦ absurd h List.not_mem_nil) (fun z hz ↦ .inl (ha z hz).1) hdf'
      have hF : FR x h a (h.block 24) (gC [(19, nS)] [] [(0, 16, 20), (0, 24, 21)] (c0.envAt k g st.data) d2) d2 :=
        { g5 := g5, g19 := n1, ans := .inl ⟨g20 w0 (by decide), g21 (v := 8#64) w1, why⟩ }
      exact ⟨_, hE.less (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ .inl h, regR hv hF.g5 hE.hp, al0 rfl rfl, fun _ ↦ hF⟩
    · obtain ⟨hE, -⟩ := Eff.swap (kp := []) hx hr hS' hh hdf hsw (fun _ h ↦ h) (fun y ↦ by show _ ↔ y ∈ h.block 24 ∧ y ∉ h.block 24; simp) fun z hz ↦ (ha z hz).1
      have hF : FR x h a [(q, 24 * ncap h)] (gC [(19, nS)] [] [(0, 16, 20), (0, 24, 21)] (c0.envAt k g st.data) d2) d2 :=
        { g5 := g5, g19 := n1
          ans := .inr (by
            rw [g20 w0 (by decide), g21 w1]
            refine ⟨rfl, hq0, hal 3 (by decide) (by show 2 ^ 3 ≤ 24 * ncap h; omega), rfl, fun i hi ↦ ?_⟩
            have hc0 : h.cap ≠ 0 := fun e ↦ by rw [e] at hi; exact absurd hi (Nat.not_lt_zero _)
            have hmem : (h.ptr, 24 * h.cap.toNat) ∈ h.block 24 := by rw [show h.block 24 = [_] from ite_eq_right hc0]; exact List.mem_singleton_self _
            exact (hby i hi).trans ((hs1.blk hmem (inRange_lt (a := h.ptr) hi) noW).trans (by rw [hm0]))) }
      exact ⟨_, hE, regR hv hF.g5 hE.hp, al0 rfl rfl, fun _ ↦ hF⟩

/-- **The end**: a refusal goes to `handle_error`, else the list's two words are written. -/
theorem sR (hp : Placed code k) (hv : Ok' x h a) (hlive : ∀ c ∈ h.block 24, Mapped x.m0.dmem c.1 c.2) (hat : HAt x k cR new (FR x h a new) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ ∃ h' : VecHdr, Swapped x.rt x.S x.σ0 x.Wr x.gv (h'.ptr, 24 * h'.cap.toNat) x.m0 st'.data ∧
      RawVecAt st'.data.dmem a h' ∧ h'.cap.toNat = ncap h ∧ 24 * h'.cap.toNat < 2 ^ 63 ∧ h'.ptr.toNat % 8 = 0 ∧
      BytesAt st'.data.dmem h'.ptr (NativeRustcX64.bytesOf x.m0.dmem h.ptr (24 * h.cap.toNat))) ∨ AllocAbort st') st := by
  have f := hat.p
  have hfit := hv.fit
  refine hat.at2.walk hp wR ⟨rfl, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ (.inr ?_), fun st' hl ↦ .done _ (.inl ?_), trivial⟩
  · rcases f.ans with ⟨-, h21, why⟩ | ⟨h20, -⟩
    · refine .of_raw hl.2.2.1 ?_ why
      rw [show reg st'.data .rdi = g 21 from hl.1.regs .rdi _ rR, h21]
      decide
    · exfalso
      have hc := hl.2.1.1
      have hE : (cR.envAt k g st.data).vars 20 = 0#64 := h20
      simp only [SBool.eval, Sym.eval, hE] at hc
      revert hc; decide
  · rcases f.ans with ⟨h20, -⟩ | ⟨-, h21, hal, rfl, hby⟩
    · exfalso
      have hc := hl.2.1.1
      have hE : (cR.envAt k g st.data).vars 20 = 1#64 := h20
      simp only [SBool.eval, Sym.eval, hE] at hc
      revert hc; decide
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hat.leave hv.ok hl.1 (lim := [(1, 0, 16)]) hl.2.2 (hv.F.symm ▸ eR) (by decide)
    have w0 := HAt.wroteW hl.1 (r := 1) (o := 0) (sz := 16) (b := g 5) rfl (by decide) fRa
    have w1 := HAt.wroteW hl.1 (r := 1) (o := 8) (sz := 16) (b := g 5) rfl (by decide) fRb
    rw [f.g5] at w0 w1
    have e19 : (g 19).toNat = ncap h := by rw [f.g19, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmem : (g 21, 24 * ncap h) ∈ [(g 21, 24 * ncap h)] := List.mem_singleton_self _
    have hnc : h.cap.toNat ≤ ncap h := by unfold ncap; omega
    refine ⟨h1, h2, ⟨g 19, g 21⟩, by show Swapped _ _ _ _ _ (g 21, 24 * (g 19).toNat) _ _; rw [e19]; exact h4.swapped h3 h6, ⟨by rw [BitVec.add_zero] at w0; exact w0, w1⟩, e19,
      by show 24 * (g 19).toNat < _; rw [e19]; omega, hal, moved_bytes (fun i hi ↦ ?_) fun i hi ↦ ?_⟩
    · have hz : InRange (g 21) (24 * ncap h) (g 21 + BitVec.ofNat 64 i) := inRange_lt (by omega)
      exact (h5.blk hmem hz (offWr hv.ok hat.hp hmem (r := 1) rfl (by rw [f.g5]; exact hv.wa) (Nat.le_refl _) _ hz)).trans (hby i hi)
    · have hc0 : h.cap ≠ 0 := fun e ↦ by rw [e] at hi; exact absurd hi (Nat.not_lt_zero _)
      exact hlive (h.ptr, 24 * h.cap.toNat) (by rw [show h.block 24 = [_] from ite_eq_right hc0]; exact List.mem_singleton_self _) i hi

end

/-! ## The contract -/

section
variable [Host] {rt : Runtime} {k S Sf : Nat}

theorem ok_of {σ : RtState} {h : VecHdr} {m : MachineData} (hpre : GrowOnePreFor 24 rt S σ h m) (hfit : GrowFits 24 h) (hS : 64 ≤ S) : Ok' (fx rt σ m S h) h (reg m .rdi) := by
  obtain ⟨hr, hrt, hhd, -, hbl, ⟨hnw, hpw⟩, hno, hgot⟩ := hpre
  have hmp : Mapped m.dmem (reg m .rdi) 16 := fun i hi ↦ by
    by_cases h8 : i < 8
    · exact hhd.1.1 i h8
    · have := hhd.2.1 (i - 8) (by omega)
      rwa [show reg m .rdi + 8#64 = reg m .rdi + BitVec.ofNat 64 8 from rfl, shift_add, show 8 + (i - 8) = i by omega] at this
  have hrg : Regions σ m S [(reg m .rdi, 16)] := by
    refine ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr'
    exact ⟨⟨hnw _ List.mem_cons_self, (List.pairwise_cons.mp hpw).1 _ List.mem_cons_self⟩, fun i hi ↦ hno _ ⟨_, List.mem_singleton_self _, inRange_lt hi⟩, hgot⟩
  have hok := Fx.of_ok (rt := rt) (gots := []) (rds := []) hrt hr hS (by decide) (fun _ h ↦ absurd h List.not_mem_nil) hrg fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hmp
  obtain ⟨h1, h2, h3⟩ := in_region hrg (List.mem_singleton_self _) (by show 0 < 16; decide)
  refine { ok := hok.give fun q hq ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩, F := rfl, gv := rfl, wa := ⟨h1, h2, h3⟩, hdr := hhd, fit := hfit }
  · obtain ⟨c, hc, hq⟩ := hq
    have hcw := hnw c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
    rcases hs with hs | ⟨r, hr, hs⟩
    · exact apart_not ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c hc) (hnw _ (List.mem_cons_of_mem _ List.mem_cons_self)) hcw hs hq
    · obtain rfl := List.mem_singleton.mp hr
      exact apart_not ((List.pairwise_cons.mp hpw).1 c (List.mem_cons_of_mem _ hc)) (hnw _ List.mem_cons_self) hcw hs hq
  · rcases hs with ⟨l, hl, -⟩ | ⟨r, hr, -⟩
    · cases hl
    · cases hr

/-- **`RawVec<Vec<u8>>::grow_one` meets its contract.** -/
theorem grow_vecs_spec (hp : Placed code k) (hfin : FinSpec rt Sf) (hS : Sf + 64 ≤ S) : GrowVecsSpec rt S := by
  intro σ h m ⟨hpre, hfit⟩
  rw [show Kraken.label! entryLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hv := ok_of hpre hfit (by omega)
  obtain ⟨hr, hrt, -, -, hbl, -⟩ := hpre
  have hp0 : Hp (fx rt σ m S h) (h.block 24) m := Hp.start (x := fx rt σ m S h) ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩ (fun c hc ↦ (hbl c hc).1) hr.2
  have h0 : HAt (fx rt σ m S h) k c0 (h.block 24) (fun _ d ↦ d = (fx rt σ m S h).m0) (g0 (fx rt σ m S h) fun _ ↦ 0) ⟨m, Host.addrOf k⟩ := by
    refine .enter hv.ok hp0 (reg0 hv rfl hp0) rfl rfl rfl (fun w hw ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (al0 rfl rfl) rfl
    obtain rfl := List.mem_singleton.mp hw
    exact .inl rfl
  have hW : (fx rt σ m S h).Wr = InRange (reg m .rdi) 16 := by
    funext q
    exact propext ⟨fun ⟨r, hr, h⟩ ↦ by rwa [List.mem_singleton.mp hr] at h, fun h ↦ ⟨_, List.mem_singleton_self _, h⟩⟩
  refine (s0 hp hv hfin hS rfl h0).bind fun st1 ⟨new, g1, h1⟩ ↦ (sR hp hv (fun c hc ↦ (hbl c hc).2.1) h1).mono fun st2 h2 ↦ h2.imp_left fun ⟨e1, e2, h', e3, e4, e5, e6, e7, e8⟩ ↦ ⟨e1, e2, h', ?_, e4, e5, e6, e7, e8⟩
  rw [hW] at e3
  exact e3

end

end

#guard_axioms grow_vecs_spec

end ProverX64V3Clmul.Whir.Open.GrowVecs
