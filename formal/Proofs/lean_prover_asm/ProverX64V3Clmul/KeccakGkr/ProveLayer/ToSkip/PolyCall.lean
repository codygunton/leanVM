module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldCalls
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutState
import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Keep
import ProverAsm.Heavy

/-!
# `prove_layer`'s call of `PolyEval::new` (x86-64)

`LRun.polyEval`: on an element of the frame, 24 tables; the other end is a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt add_add_ofNat)
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open ToSkip (ConstAt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Field.Powers (powersFrame Area F192At)

set_option Elab.async false

public section

variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {Si : Nat} {R : MachineState → Prop}

/-- **A call of `PolyEval::new`** on the element at the frame's offset `p`, for 24 bytes, its `Vec` at `o`. Its other end is a failed allocation. -/
theorem LRun.polyEval (hev : PolyEvalAt c.rt Si) (hSi : Fits c (Si + PolyEval.frameBytes + powersFrame)) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64)
    (hdf : st.data.df = false) (hpc : st.pc = Kraken.label! PolyEvalNew.entryLabel) {o p : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 p) (hdx : reg st.data .rdx = 24#64)
    (ho : 16 ≤ o ∧ o + 24 ≤ 74480) (hp : 16 ≤ p ∧ p + 24 ≤ 74480) (hop : o + 24 ≤ p ∨ p + 24 ≤ o) {x : E} (hx : ElemAt st.data.dmem (c.l + BitVec.ofNat 64 p) x)
    (hab : ∀ st', AllocAbort st' → Reaches st st' → R st')
    (cont : ∀ st' σ' buf, st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines ((buf, 147456) :: bl) sp' pf' pv σ' st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16), (o, o + 24)] st.data σ' st'.data →
      WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 24 → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 8)) 8 buf.toNat → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 24 → EvalAt st'.data.dmem buf x 24 →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have fo := h.frameArea he hr hdf (Si := Si + PolyEval.frameBytes) hSi ho.1 (by decide : 0 < 24) ho.2
  have fp := h.frameArea he hr hdf (Si := Si + PolyEval.frameBytes) hSi hp.1 (by decide : 0 < 24) hp.2
  obtain ⟨t1, t2⟩ := List.cons_subset.mp powers_image
  have t2 := t2 (List.mem_singleton_self _)
  have K1 := h.tableArea he hr hdf (Si := Si + PolyEval.frameBytes) hSi t1 (by decide : 0 < 4) (by decide)
  have K2 := h.tableArea he hr hdf (Si := Si + PolyEval.frameBytes) hSi t2 (by decide : 0 < 16) (by decide)
  have hap : ∀ {t : Label × List UInt8} (_ : t ∈ proveImageAll.tables) {n : Nat} (_ : 0 < n) (_ : n ≤ t.2.length), Apart (c.l + BitVec.ofNat 64 o) 24 (addrOf t.1) n := fun {t} ht {n} h0 hn ↦ by
    have := h.frameTables he hr hdf hSi ho.1 (by decide : 0 < 24) ho.2 (ts := [t]) (fun t' ht' ↦ by rw [List.mem_singleton.mp ht']; exact ht) (fun t' ht' ↦ by rw [List.mem_singleton.mp ht']; omega) t
      (List.mem_singleton_self _)
    exact this.imp_right fun h' ↦ Nat.le_trans (Nat.add_le_add_left hn _) h'
  obtain ⟨hrt, hcr, -⟩ := h.callPre he hr hdf hSi
  have hn : (reg st.data .rdx).toNat = 24 := by rw [hdx]; rfl
  have hpre : PolyEval.PolyEvalPre c.rt Si σc (toF x) st.data :=
    { rt := hrt, df := hdf, rsp16 := hcr.1, n := by rw [hn]; decide, got := h.gotAt he hr hdf hSi (by decide) (by decide), out := by rw [hdi]; exact fo
      outGot := by rw [hdi]; exact (h.lst he (r := 8) hr hdf).gotFrame ho.2
      xp := by rw [hsi]; exact fp
      x := by rw [hsi]; exact hx
      one := K1, oneBytes := (h.const he t1).bytes, spill := K2, spillBytes := (h.const he t2).bytes
      spill16 := (he.image.1.table _ t2).2
      outX := by
        rw [hdi, hsi]
        have e1 : (c.dc.base + BitVec.ofNat 64 o).toNat = c.dc.base.toNat + o := he.frameOk.1.base_add (show o < 74480 by omega)
        have e2 : (c.dc.base + BitVec.ofNat 64 p).toNat = c.dc.base.toNat + p := he.frameOk.1.base_add (show p < 74480 by omega)
        have e3 : c.dc.base = c.l := rfl
        rw [e3] at e1 e2
        unfold Apart
        omega
      outOne := by rw [hdi]; exact hap t1 (by decide) (by decide)
      outSpill := by rw [hdi]; exact hap t2 (by decide) (by decide) }
  have hst : st = ⟨st.data, Kraken.label! PolyEvalNew.entryLabel⟩ := by rw [← hpc]
  have hrun := hev σc (toF x) st.data hpre
  rw [← hst] at hrun
  refine (eventually_reaches hrun).bind fun st' ⟨h', hre⟩ ↦ ?_
  rcases h' with ⟨h1, h2, ⟨hsv, hdf', σ', cap, buf, w0, w1, w2, hv, hF, hl⟩, hhk⟩ | h'
  swap
  · exact .done _ (hab st' h' hre)
  rw [hn] at hl hv
  obtain ⟨-, rfl, hl, hborn⟩ := hl.resolve_left fun h ↦ by cases h.1
  rw [hdi] at w0 w1 w2 hF
  rw [hdx] at w0 w2
  have hnew : ∀ p, InRange buf 147456 p → Born σc st.data.dmem p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    exact hborn i hi
  have hap' : ∀ b ∈ bl, Apart buf 147456 b.1 b.2 := fun b hb ↦ by
    have hpw := (Skip.Frame.of_base hF hhk).2.2.1.2.1
    unfold LiveDisjoint at hpw
    rw [hl] at hpw
    exact (List.pairwise_cons.mp hpw).1 b (h.blocks b hb).1
  obtain ⟨a1, a2⟩ := h.after (bl' := (buf, 147456) :: bl) (D := fun _ ↦ False) he hr hdf hSi (Skip.Frame.of_base hF hhk) h2 hdf' (hsv.1 .rbp rfl) (dr := [(0, 16), (o, o + 24)]) (List.mem_cons_self ..)
    (fun q hq ↦ hq.imp_right fun hq ↦ .inl <| by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), o + i, by omega, by simp, by simp only; omega, add_add_ofNat _ _ _⟩) (fun _ hq ↦ hq.elim)
    (fun _ hq ↦ hq.elim) (fun b hb ↦ .inl (hl ▸ List.mem_cons_of_mem _ hb))
    (fun b hb ↦ by
      rw [hl] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr fun p hp ↦ .inl (hnew p hp)
      · exact .inl hb)
    (fun b hb ↦ by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hl ▸ List.mem_cons_self .., .inr fun p hp ↦ .inl (hnew p hp)⟩
      · exact ⟨hl ▸ List.mem_cons_of_mem _ (h.blocks b hb).1, .inl hb⟩) (List.pairwise_cons.mpr ⟨fun b hb ↦ hap' b hb, h.blApart⟩)
  have kf : ∀ {p v : BitVec 64}, KeccakF.WordAt st'.data.dmem p v → WordAt st'.data.dmem p 8 v.toNat := fun h ↦ ToSkip.kf_word.mp h
  refine cont st' σ' buf h1 (fun r hr ↦ hsv.1 r hr) a1 a2 (kf w0) (by rw [← add_add_ofNat]; exact kf w1) (by rw [← add_add_ofNat]; exact kf w2) fun i hi ↦ ?_
  obtain ⟨e, he1, he2⟩ := hv (i / 256) (by omega) (i % 256) (by omega)
  rw [show 6144 * (i / 256) + 24 * (i % 256) = 24 * i by omega] at he1
  have : toF (ProverAsm.Model.KeccakGkr.Clmul.PolyEval.new x 24 (i / 256) (i % 256)) = e := by
    rw [show ProverAsm.Model.KeccakGkr.Clmul.PolyEval.new x 24 (i / 256) (i % 256) = e.toE from he2.symm]
    rfl
  show F192At _ _ _
  rw [this]
  exact he1

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.polyEval
