module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Calls
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunCalls2
import ProverAsm.Heavy

/-!
# The call of `bind` in `prove_layer` (x86-64)

`BindAt`: `bind`'s contract as `prove_layer` takes it, with the hole of the C library's data left alone. `LRun.bind`: from the callee's entry to its return, where the point's buffer has room for one element more. The challenge, the
coefficients, the value and the point's `Vec` are in the frame, at the kit's offsets `oo`, `oc`, `ov`, `op`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort GrowFits)
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Layer.Bind
open ProverX64V3Clmul.Field.Powers (spillBytes)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **`bind`'s contract as `prove_layer` takes it.** -/
def BindAt [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ a sponge proof openings h cs pt hp, proof.length + 24 < 2 ^ 61 → GrowFits f192Bytes hp → SpecOrAbort (Kraken.label! bindLabel) (BindPre rt S σ a sponge proof openings h cs pt hp)
    fun m m' ↦ BindPost rt S σ a sponge proof openings h cs pt hp m m' ∧ HoleKept m m'

end

public section

theorem bindTab_mem : (tabLabel, spillBytes) ∈ proveImageAll.tables := by decide +kernel

theorem bindTab_align : (tabLabel, 16) ∈ proveImageAll.aligns := by decide +kernel

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

/-- A constant of the file is off the transcript and off what the run may hand out. -/
theorem LEntry.table_off (he : LEntry c) {l : Label} {bs : List UInt8} (hl : (l, bs) ∈ proveImageAll.tables) {q : BitVec 64} (hq : InRange (addrOf l) bs.length q) :
    ¬InRange c.ps psSize q ∧ ¬InRegions c.h.blocks q ∧ ¬Prov c q := by
  have hr : (addrOf l, bs.length) ∈ proveImageAll.fixed := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hl, rfl⟩)))
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := he.image.2 q ⟨_, hr, hq⟩
  refine ⟨o5, o6, ?_⟩
  rintro (h | h | h | h)
  · exact o2 h
  · exact ProverX64V3Clmul.KeccakGkr.Prove.not_unm_of_isSome o1 h
  · exact o7 (.inr (.inr h))
  · exact o6 (block_blocks h)

end

variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {S : Nat} {R : MachineState → Prop}

/-- **A call of `bind`** on the coefficients `cs`. Its other end is a failed allocation. -/
theorem LRun.bind (hbind : BindAt c.rt S) (hSi : Fits c (bindStack S)) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! bindLabel) {oo oc ov op : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 oo) (hsi : reg st.data .rsi = c.ps) (hdx : reg st.data .rdx = c.l + BitVec.ofNat 64 oc)
    (hcx : reg st.data .rcx = c.l + BitVec.ofNat 64 ov) (h8 : reg st.data .r8 = c.l + BitVec.ofNat 64 op)
    (hfs : ∀ f ∈ [(oc, 72), (ov, 24), (op, 24), (oo, 24)], 16 ≤ f.1 ∧ 0 < f.2 ∧ f.1 + f.2 ≤ 74480)
    (hfp : [(oc, 72), (ov, 24), (op, 24), (oo, 24)].Pairwise fun f g ↦ f.1 + f.2 ≤ g.1 ∨ g.1 + g.2 ≤ f.1)
    {cs pt : List E} (hcs : cs.length = 3) (hcb : BytesAt st.data.dmem (c.l + BitVec.ofNat 64 oc) (cs.flatMap E.toBytes)) {p : BitVec 64} {cap : Nat} (hcap : cap < 2 ^ 57) (hroom : pt.length < cap)
    (hbl : (p, 24 * cap) ∈ bl) (hw : WordAt st.data.dmem (c.l + BitVec.ofNat 64 op) 8 cap ∧ WordAt st.data.dmem (c.l + BitVec.ofNat 64 op + 8#64) 8 p.toNat ∧
      WordAt st.data.dmem (c.l + BitVec.ofNat 64 op + 16#64) 8 pt.length) (hpt : BytesAt st.data.dmem p (pt.flatMap E.toBytes)) (hgr : sp'.ground = none) (hlen : pf'.length + 24 < 2 ^ 61)
    {bl' : List Region} (hsub : bl'.Sublist bl) (hno : (p, 24 * cap) ∉ bl')
    (hab : ∀ st', AllocAbort st' → Reaches st st' → R st')
    (cont : ∀ st' σ' pv' r v sp2 pf2, st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      drive (ProverAsm.Model.KeccakGkr.Layer.bindRound cs) sp' pf' = some ((r, v), sp2, pf2) → LRun c lines ((p, 24 * cap) :: bl') sp2 pf2 pv' σ' st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (InRegions (pv.block 1 ++ [(p, 24 * cap)])) (InRange c.ps psSize)) [(0, 16), (oo, oo + 24), (ov, ov + 24), (op, op + 24)] st.data σ' st'.data →
      BytesAt st'.data.dmem (c.l + BitVec.ofNat 64 oo) r.toBytes → BytesAt st'.data.dmem (c.l + BitVec.ofNat 64 ov) v.toBytes →
      (WordAt st'.data.dmem (c.l + BitVec.ofNat 64 op) 8 cap ∧ WordAt st'.data.dmem (c.l + BitVec.ofNat 64 op + 8#64) 8 p.toNat ∧ WordAt st'.data.dmem (c.l + BitVec.ofNat 64 op + 16#64) 8 (pt.length + 1)) →
      BytesAt st'.data.dmem p ((pt ++ [r]).flatMap E.toBytes) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let hp : VecHdr := ⟨BitVec.ofNat 64 cap, p⟩
  have hcN : hp.cap.toNat = cap := by show (BitVec.ofNat 64 cap).toNat = cap; rw [BitVec.toNat_ofNat]; omega
  have hc0 : hp.cap ≠ 0 := fun e ↦ by have := congrArg BitVec.toNat e; rw [hcN] at this; simp at this; omega
  have hbk : hp.block 24 = [(p, 24 * cap)] := by
    unfold VecHdr.block
    rw [ite_eq_right hc0, hcN]
  let a : Args := ⟨c.l + BitVec.ofNat 64 oo, c.ps, c.l + BitVec.ofNat 64 oc, c.l + BitVec.ofNat 64 ov, c.l + BitVec.ofNat 64 op⟩
  obtain ⟨hrt, hcr, hSi'⟩ := h.callPre he hr hdf hSi
  have L := h.lst he (r := 8) hr hdf
  have hfr := he.frameOk.1
  have hP := h.psPre he hr hdf hSi (fs := [(oc, 72), (ov, 24), (op, 24), (oo, 24)]) (bs := [(p, 24 * cap)]) hfs hfp (List.singleton_sublist.mpr hbl)
  have hlv := (h.blocks _ hbl).1
  obtain ⟨m1, m2, -, -, m5, -⟩ := h.frame.2.2.1.2.2 _ hlv
  -- The constant, apart from all that the call touches.
  obtain ⟨t1, -, t3⟩ := h.tableAt he bindTab_mem
  have tal : (addrOf tabLabel).toNat % 16 = 0 := he.link.align _ bindTab_align
  have tN : NoWrap (addrOf tabLabel) 16 := by
    have := (addrOf tabLabel).isLt
    unfold NoWrap
    omega
  have tOff : ∀ q, InRange (addrOf tabLabel) 16 q → ¬scratchRet st.data (bindStack S) q ∧ ¬σc.own q ∧ ¬PsB c pv q ∧ ¬InRange p (24 * cap) q ∧ ∀ o < 74480, q ≠ c.l + BitVec.ofNat 64 o := fun q hq ↦ by
    obtain ⟨k1, k2, k3⟩ := t3 q hq
    obtain ⟨o1, o2, o3⟩ := he.table_off bindTab_mem (q := q) hq
    refine ⟨fun hs ↦ k3 (scratchRet_stk hfr hr hSi' hs), k2, ?_, fun hb ↦ o3 ((h.blocks _ hbl).2.2 q hb), fun o ho e ↦ k3 (e ▸ hfr.frame_stack (o := o) ho)⟩
    rintro (h' | ⟨b, hb, hin⟩)
    · exact o1 h'
    · exact (hT_blocks hb).elim (fun hb ↦ o3 (h.pvFrom q ⟨b, hb, hin⟩)) fun hb ↦ o2 ⟨b, hb.1, hin⟩
  have hD := hP.2.2.2.2.1
  have tApart : ∀ r ∈ stackRegion st.data (bindStack S) :: a.own ++ (hT c pv).blocks ++ hp.block 24, Apart (addrOf tabLabel) 16 r.1 r.2 := fun r hr' ↦ by
    have key : NoWrap r.1 r.2 ∧ 0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → scratchRet st.data (bindStack S) q ∨ PsB c pv q ∨ InRange p (24 * cap) q ∨ ∃ o < 74480, q = c.l + BitVec.ofNat 64 o := by
      have fk : ∀ f ∈ [(oc, 72), (ov, 24), (op, 24), (oo, 24)], frameReg c f ∈ stackRegion st.data (bindStack S) :: ((rcAddr, rcSize) :: (List.map (frameReg c) [(oc, 72), (ov, 24), (op, 24), (oo, 24)] ++ [(p, 24 * cap)])) ++
          (c.ps, psSize) :: (hT c pv).blocks := fun f hf ↦ List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hf))))
      have fr : ∀ f ∈ [(oc, 72), (ov, 24), (op, 24), (oo, 24)], ∀ q, InRange (frameReg c f).1 (frameReg c f).2 q → ∃ o < 74480, q = c.l + BitVec.ofNat 64 o := fun f hf q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        have hi : i < f.2 := hi
        exact ⟨f.1 + i, by have := (hfs f hf).2.2; omega, Prove.add_add_ofNat _ _ _⟩
      rcases List.mem_append.mp hr' with hr' | hr'
      · rcases List.mem_append.mp hr' with hr' | hr'
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨hD.1 _ (List.mem_append_left _ (List.mem_cons_self ..)), Nat.succ_pos _, fun q hq ↦ .inl hq⟩
          · simp only [a, Args.own, List.mem_cons, List.not_mem_nil, or_false] at hr'
            rcases hr' with rfl | rfl | rfl | rfl
            · exact ⟨hD.1 _ (fk (oo, 24) (by simp)), Nat.succ_pos _, fun q hq ↦ .inr (.inr (.inr (fr (oo, 24) (by simp) q hq)))⟩
            · exact ⟨hD.1 _ (fk (ov, 24) (by simp)), Nat.succ_pos _, fun q hq ↦ .inr (.inr (.inr (fr (ov, 24) (by simp) q hq)))⟩
            · exact ⟨hD.1 _ (fk (op, 24) (by simp)), Nat.succ_pos _, fun q hq ↦ .inr (.inr (.inr (fr (op, 24) (by simp) q hq)))⟩
            · exact ⟨he.psNoWrap, (show 0 < psSize by decide), fun q hq ↦ .inr (.inl (.inl hq))⟩
        · exact ⟨hD.1 _ (List.mem_append_right _ (List.mem_cons_of_mem _ hr')), Prove.psBlocks_pos hr', fun q hq ↦ .inr (.inl (.inr ⟨r, hr', hq⟩))⟩
      · rw [hbk, List.mem_singleton] at hr'
        subst hr'
        exact ⟨m2, m5, fun q hq ↦ .inr (.inr (.inl hq))⟩
    refine apartB (a := (addrOf tabLabel, 16)) tN key.1 (Nat.succ_pos _) key.2.1 fun q h1 h2 ↦ ?_
    obtain ⟨o1, -, o3, o4, o5⟩ := tOff q h1
    rcases key.2.2 q h2 with h' | h' | h' | ⟨o, ho, h'⟩
    · exact o1 h'
    · exact o3 h'
    · exact o4 h'
    · exact o5 o ho h'
  have fMap : ∀ {o n : Nat}, o + n ≤ 74480 → Mapped st.data.dmem (c.l + BitVec.ofNat 64 o) n := fun ho i hi ↦ by
    rw [Prove.add_add_ofNat]; exact (L.frameAt (o := _ + i) (by omega)).1
  have b1 := hfs (ov, 24) (by simp); have b2 := hfs (oo, 24) (by simp); have b3 := hfs (op, 24) (by simp)
  simp only at b1 b2 b3
  have hpre : BindPre c.rt S σc a sp' pf' c.os (hT c pv) cs pt hp st.data := by
    refine ⟨hcr, ⟨hdi, hsi, hdx, hcx, h8⟩, by rw [hbk]; exact hP, h.rcAt he, ⟨t1, tal, tN, ?_, tApart⟩, hgr, hcs, hcb, fMap (o := ov) (n := 24) (by omega), fMap (o := oo) (n := 24) (by omega),
      ⟨⟨by rw [hcN]; exact hw.1, hw.2.1, hw.2.2, by rw [hcN]; omega⟩, by rw [hbk]; intro b hb; rw [List.mem_singleton.mp hb]; exact ⟨hlv, m1, m2⟩, hpt⟩, fun r hr' ↦ ?_⟩
    · rintro q ⟨b, hb, hq⟩
      rw [List.mem_singleton.mp hb] at hq
      exact (tOff q hq).2.1
    · simp only [a, Args.own, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl
      · exact L.gotFrame (o := oo) (n := 24) (by omega)
      · exact L.gotFrame (o := ov) (n := 24) (by omega)
      · exact L.gotFrame (o := op) (n := 24) (by omega)
      · exact he.psGot
  have hgf : GrowFits f192Bytes hp := by
    show 24 * max (2 * hp.cap.toNat) 4 + 8 ≤ 2 ^ 63
    rw [hcN]; omega
  have hrun := hbind σc a sp' pf' c.os (hT c pv) cs pt hp hlen hgf st.data hpre
  rw [← hpc] at hrun
  refine (eventually_reaches (s := st) hrun).bind fun st' ⟨h', hre⟩ ↦ ?_
  rcases h' with ⟨h1, h2, ⟨r, v, sp2, pf2, hdr, σ', pv', hp', hpost, hps, -, hbo, hbv, ⟨⟨w1, w2, w3, -⟩, -, hpb⟩, hpu, hsw, hhd, hno', hdj, hdf'⟩, hhk⟩ | hab'
  swap
  · exact .done _ (hab st' hab' hre)
  have hpe : hp' = hp := by
    rcases hpu with ⟨-, e⟩ | ⟨e, -⟩
    · exact e
    · rw [hcN] at e; omega
  subst hpe
  have hgv : given (hT c pv) hp = pv.block 1 ++ [(p, 24 * cap)] := by show pv.block 1 ++ hp.block 24 = _; rw [hbk]
  rw [hgv] at hpost hsw hhd
  rw [show hp.block f192Bytes = [(p, 24 * cap)] from hbk] at hsw hhd hno' hdj
  have hF := frame_of_rel (W := InRegions a.own) (G := InRegions (pv.block 1 ++ [(p, 24 * cap)])) hpost
    (fun q ⟨b, hb, hq⟩ ↦ (List.mem_append.mp hb).imp (fun hb ↦ ⟨b, hb, hq⟩) fun hb ↦ ⟨b, hb, hq⟩) (fun _ hq ↦ hq) (fun q ⟨b, hb, hq⟩ ↦ hno' q ⟨b, ?_, hq⟩) hhk
  swap
  · have key : ∀ b ∈ a.own, b = (a.ps, psSize) ∨ b ∈ a.extra := fun b hb ↦ by
      simp only [Args.own, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact .inr (by simp [Args.extra])
      · exact .inr (by simp [Args.extra])
      · exact .inr (by simp [Args.extra])
      · exact .inl rfl
    exact List.mem_append_left _ ((key b hb).elim (fun e ↦ e ▸ List.mem_cons_self ..) fun h ↦ List.mem_cons_of_mem _ h)
  have hWd : ∀ q, InRegions a.own q → InDr c [(0, 16), (oo, oo + 24), (ov, ov + 24), (op, op + 24)] q ∨ InRange c.ps psSize q ∨ False := fun q ⟨b, hb, hq⟩ ↦ by
    have fr : ∀ {o : Nat}, o + 24 ≤ 74480 → (o, o + 24) ∈ [(0, 16), (oo, oo + 24), (ov, ov + 24), (op, op + 24)] → InRange (c.l + BitVec.ofNat 64 o) 24 q → InDr c [(0, 16), (oo, oo + 24), (ov, ov + 24), (op, op + 24)] q := fun {o} ho hm hq ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact ⟨_, hm, o + i, by omega, by simp, by simp only; omega, Prove.add_add_ofNat _ _ _⟩
    simp only [a, Args.own, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact .inl (fr (by omega) (by simp) hq)
    · exact .inl (fr (by omega) (by simp) hq)
    · exact .inl (fr (by omega) (by simp) hq)
    · exact .inr (.inl hq)
  have hap : (pv'.block 1 ++ [(p, 24 * cap)]).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    refine List.pairwise_append.mpr ⟨block_pair _ _, List.pairwise_singleton .., fun x hx y hy ↦ ?_⟩
    have hd := (List.pairwise_cons.mp hdj.2).2
    exact Or.symm ((List.pairwise_append.mp hd).2.2 y (List.mem_append_right _ hy) x (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))))
  have hfrom : ∀ b ∈ pv'.block 1 ++ [(p, 24 * cap)], ∀ q, InRange b.1 b.2 q → Born σc st.data.dmem q ∨ InRegions (pv.block 1 ++ [(p, 24 * cap)]) q := fun b hb q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact or_assoc.mpr ((hhd b hb).2.2 i hi).1
  obtain ⟨a1, a2⟩ := h.moved (D := fun _ ↦ False) (gone := [(p, 24 * cap)]) (keep := bl') (nb := [(p, 24 * cap)]) (pv' := pv') he hr hdf hSi hF h2 hdf' (hpost.1.1 .rbp rfl) (List.mem_cons_self ..) hWd (fun _ hq ↦ hq.elim)
    (fun b hb ↦ List.mem_singleton.mp hb ▸ hbl) hsub (fun b hb hb' ↦ hno (List.mem_singleton.mp hb' ▸ hb)) hps hsw (fun b hb ↦ .inr (hfrom b hb)) hap
  refine cont st' σ' pv' r v sp2 pf2 h1 hpost.regs hdr a1 (a2.sub fun q hq ↦ ⟨hq.1, hq.2.1, fun h' ↦ hq.2.2 (h'.resolve_right id)⟩) hbo hbv ⟨by rw [← hcN]; exact w1, w2, ?_⟩ hpb
  rw [List.length_append] at w3
  exact w3

end

#guard_axioms LRun.bind

end ProverX64V3Clmul.KeccakGkr.ProveLayer
