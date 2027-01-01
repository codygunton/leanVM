module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Kit
public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Main
public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Contract
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Eval
public import Bridge.ProverAsm.Statement.KeccakGkr.Layer
import ProverAsm.Heavy

/-!
# `prove_layer`'s calls of field functions between the product polynomial and the skip rounds (x86-64)

- `LRun.square`, `LRun.mul`: `E::square` and `<E as Mul>::mul` on elements of the frame;
- `LRun.muAt`: `mu_at` on the point in the frame, its 16 weights in the frame. Its other end is a failed allocation (`MuAtAbort`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Statement (TablesAt TableAt ApartTables)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Bus.X64.LayoutTables (ESquareSpec ESquarePre eSquareLabel EMulSpec EMulPre eMulLabel)
open ProverAsm.Statement.Bus (squareRodata clmulRodata)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt add_add_ofNat
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt add_add_ofNat)
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open ToSkip (ConstAt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Layer.MuAt (MuAtPre MuAtPost muAtLabel muFrame)
open ProverX64V3Clmul.Field.Powers (powersFrame Area F192At)

@[expose] public section

/-- **`mu_at`'s contract as `prove_layer` takes it**: a return with the hole of the C library's data left alone, or a failed allocation. -/
def MuAtAt [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ s, SpecOrAbort (Kraken.label! muAtLabel) (MuAtPre rt S σ s) fun m m' ↦ MuAtPost rt S σ s m m' ∧ HoleKept m m'

end

public section

variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData} {Si : Nat}

/-- Bytes off the callee's stack are apart from it. -/
theorem LRun.stackApart (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) (hSi : Si ≤ 32760) {a : BitVec 64} {n : Nat} (hn : NoWrap a n) (h0 : 0 < n)
    (hoff : ∀ q, InRange a n q → ¬scratchRet d Si q) : Apart a n (rspOf d - BitVec.ofNat 64 Si) (Si + 8) := by
  obtain ⟨⟨⟨a1, a2, -⟩, -⟩, -, -⟩ := h.callPre he hr hdf hSi
  have hN : NoWrap (rspOf d - BitVec.ofNat 64 Si) (Si + 8) := by
    have : (rspOf d - BitVec.ofNat 64 Si).toNat = (rspOf d).toNat - Si := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans a1), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt a1 (BitVec.isLt _))]
    unfold NoWrap
    omega
  exact apartB (a := (a, n)) (b := (_, _)) hn hN h0 (Nat.succ_pos _) fun q h1 h2 ↦ hoff q h1 h2

/-- A range of the frame from the offset `16` on: mapped, no wrap, apart from the callee's stack. -/
theorem LRun.frameArg (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) (hSi : Si ≤ 32760) {o n : Nat} (h16 : 16 ≤ o) (h0 : 0 < n) (ho : o + n ≤ 74480) :
    Mapped d.dmem (c.l + BitVec.ofNat 64 o) n ∧ NoWrap (c.l + BitVec.ofNat 64 o) n ∧ Apart (c.l + BitVec.ofNat 64 o) n (rspOf d - BitVec.ofNat 64 Si) (Si + 8) := by
  have hfr := he.frameOk.1
  have L := h.lst he (r := 8) hr hdf
  have hnw : NoWrap (c.l + BitVec.ofNat 64 o) n := by
    have e : (c.dc.base + BitVec.ofNat 64 o).toNat = c.dc.base.toNat + o := hfr.base_add (show o < 74480 by omega)
    have t := hfr.top
    have k : skipK.fsz = 74480 := rfl
    show (c.dc.base + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
    omega
  refine ⟨fun i hi ↦ by rw [add_add_ofNat]; exact (L.frameAt (o := o + i) (by omega)).1, hnw, h.stackApart he hr hdf hSi hnw h0 fun q hq hs ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  rw [add_add_ofNat] at hs
  exact L.offScratch (by have := he.frameOk.2; omega) (by omega) (by omega) hs

/-- Tables of the linked file, as a callee asks for them. -/
theorem LRun.tablesAt (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) (hSi : Si ≤ 32760) {ts : List (Label × List UInt8)}
    (hts : ts ⊆ proveImageAll.tables) (hpos : ∀ t ∈ ts, 0 < t.2.length) : TablesAt d Si ts := fun t ht ↦ by
  have K := h.const he (hts ht)
  refine ⟨⟨K.bytes, (he.image.1.table t (hts ht)).2⟩, fun i hi ↦ by rw [K.bytes i hi]; rfl, K.noWrap, h.stackApart he hr hdf hSi K.noWrap (hpos t ht) fun q hq hs ↦ (K.off q hq).1 (he.stk_ret ?_)⟩
  exact scratchRet_stk he.frameOk.1 hr (by have := he.frameOk.2; omega) hs

/-- A range of the frame is apart from the tables. -/
theorem LRun.frameTables (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {o n : Nat} (h16 : 16 ≤ o) (h0 : 0 < n) (ho : o + n ≤ 74480)
    {ts : List (Label × List UInt8)} (hts : ts ⊆ proveImageAll.tables) (hpos : ∀ t ∈ ts, 0 < t.2.length) : ApartTables (c.l + BitVec.ofNat 64 o) n ts := fun t ht ↦ by
  have K := h.const he (hts ht)
  refine apartB (a := (_, n)) (b := (_, _)) (h.frameArg he hr hdf (Nat.zero_le _) h16 h0 ho).2.1 K.noWrap h0 (hpos t ht) fun q hq hk ↦ (K.off q hk).1 (he.stk_ret ?_)
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  rw [add_add_ofNat]
  exact he.frameOk.1.frame_stack (o := o + i) (show o + i < 74480 by omega)

omit [Kraken.Labels] in
/-- An element's bytes as the field's contracts have them. -/
theorem ElemAt.bytes {d : DataMem} {p : BitVec 64} {x : E} (h : ElemAt d p x) : BytesAt d p x.toBytes := by
  have h' := Layer.Bind.f192_bytes (e := toF x) h
  rwa [ProverAsm.Model.KeccakGkr.Callees.toE_toF] at h'

omit [Kraken.Labels] in
theorem ElemAt.of_bytes {d : DataMem} {p : BitVec 64} {x : E} (h : BytesAt d p x.toBytes) : ElemAt d p x :=
  Layer.Bind.bytes_f192 (e := toF x) (by rwa [ProverAsm.Model.KeccakGkr.Callees.toE_toF])

omit [Kraken.Labels] in
theorem square_image : squareRodata ⊆ proveImageAll.tables := by decide +kernel
omit [Kraken.Labels] in
theorem clmul_image : clmulRodata ⊆ proveImageAll.tables := by decide +kernel

omit [Kraken.Labels] in
theorem powers_image : [(Field.Powers.oneLabel, [1, 0, 0, 0]), (Field.Powers.spillLabel, Field.Powers.spillBytes)] ⊆ proveImageAll.tables := by decide +kernel

omit [Kraken.Labels] in
theorem rmfe_image : (Layer.MuAt.rmfeLabel, ProverAsm.Statement.KeccakGkr.rmfeBytes) ∈ proveImageAll.tables := by decide +kernel

omit [Kraken.Labels] in
theorem rmfe_emb : (ProverAsm.Statement.KeccakGkr.rmfeBytes.drop 2048).take 64 = Layer.MuAt.embBytes ∧ ProverAsm.Statement.KeccakGkr.rmfeBytes.length = 2116 ∧ Layer.MuAt.embBytes.length = 64 := by decide +kernel

/-- A table of the linked file as an area that a callee reads, its first `n` bytes. -/
theorem LRun.tableArea (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) (hSi : Si + powersFrame ≤ 32760) {t : Label × List UInt8}
    (ht : t ∈ proveImageAll.tables) {n : Nat} (h0 : 0 < n) (hn : n ≤ t.2.length) : Area Si σc d (addrOf t.1) n := by
  have K := h.const he ht
  have sub : ∀ q, InRange (addrOf t.1) n q → InRange (addrOf t.1) t.2.length q := fun q hq ↦ Nat.lt_of_lt_of_le hq hn
  have hnw : NoWrap (addrOf t.1) n := Nat.le_trans (Nat.add_le_add_left hn _) K.noWrap
  refine ⟨fun i hi ↦ (by have := K.bytes i (by omega); show (d.dmem.get? ((Kraken.label! t.1).toBitVec + _)).isSome = true; rw [this]; rfl), hnw, Or.symm (h.stackApart he hr hdf hSi hnw h0 fun q hq hs ↦ (K.off q (sub q hq)).1 (he.stk_ret ?_)),
    fun i hi ho ↦ (K.off _ (sub _ (inRange_of_lt _ hi))).2.1 (.inl ho)⟩
  exact scratchRet_stk he.frameOk.1 hr (by have := he.frameOk.2; omega) hs

/-- A range of the frame as an area that a callee reads or writes. -/
theorem LRun.frameArea (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) (hSi : Si + powersFrame ≤ 32760) {o n : Nat} (h16 : 16 ≤ o) (h0 : 0 < n)
    (ho : o + n ≤ 74480) : Area Si σc d (c.l + BitVec.ofNat 64 o) n := by
  obtain ⟨a1, a2, a3⟩ := h.frameArg he hr hdf hSi h16 h0 ho
  exact ⟨a1, a2, Or.symm a3, fun i hi ↦ by rw [add_add_ofNat]; exact ((h.lst he (r := 8) hr hdf).frameAt (o := o + i) (by omega)).2⟩

/-- The GOT slots of some of the runtime's functions, as a callee asks for them. -/
theorem LRun.gotAt (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) (hSi : Si ≤ 32760) {syms : List Label} (hs : ∀ l ∈ syms, l ∈ runtimeSyms) (hd : syms.Nodup) :
    GotAt d Si [] syms := by
  have hg := h.frame.2.2.2.2.2.1
  have hsy : Std.Symm fun l l' : Label ↦ Apart (gotAddr l) 8 (gotAddr l') 8 := ⟨fun _ _ h ↦ h.symm⟩
  refine ⟨fun l hl ↦ ?_, List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {a b} ha hb hne ↦ hg.2.2.forall (hs a ha) (hs b hb) hne) hd⟩
  obtain ⟨h1, h2, -⟩ := hg.1 l (hs l hl)
  refine ⟨bytesAt_of_word h1, h2, h.stackApart he hr hdf hSi h2 (by decide) fun q hq hs' ↦ ?_, fun _ ha ↦ absurd ha List.not_mem_nil⟩
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  exact (h.got_off he (hs l hl) hi).1 (he.stk_ret (scratchRet_stk he.frameOk.1 hr (by have := he.frameOk.2; omega) hs'))

end

public section

variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {Si : Nat} {R : MachineState → Prop}

/-- **A call of `E::square`** of the element at the frame's offset `p`, its result at `o`. -/
theorem LRun.square (hsq : ESquareSpec Si) (hSi : Si ≤ 32760) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! eSquareLabel) {o p : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 p) (ho : 16 ≤ o ∧ o + 24 ≤ 74480)
    (hp : 16 ≤ p ∧ p + 24 ≤ 74480) {x : E} (hx : ElemAt st.data.dmem (c.l + BitVec.ofNat 64 p) x)
    (cont : ∀ st', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines bl sp' pf' pv σc st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16), (o, o + 24)] st.data σc st'.data → ElemAt st'.data.dmem (c.l + BitVec.ofNat 64 o) (x * x) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have fo := h.frameArg he hr hdf hSi ho.1 (by decide) ho.2
  have fp := h.frameArg he hr hdf hSi hp.1 (by decide) hp.2
  have hpre : ESquarePre Si x st.data := by
    unfold ESquarePre
    rw [hdi, hsi]
    exact ⟨(h.callPre he hr hdf hSi).1.1, h.tablesAt he hr hdf hSi square_image (by decide), ⟨fp.2.1, by rw [List.flatMap_singleton]; exact hx.bytes⟩, fo.1, fo.2, fp.2,
      h.frameTables he hr hdf ho.1 (by decide) ho.2 square_image (by decide)⟩
  refine Eventually.bind ((hsq x).apply hpc hpre) fun st' ⟨h1, h2, hsv, hv, hs, hdf'⟩ ↦ ?_
  rw [hdi] at hv hs
  obtain ⟨a1, a2⟩ := h.wrote he hr hdf hSi ho.2 hsv.2 hs h2 (hdf'.trans hdf)
  exact cont st' h1 (fun r hr ↦ hsv.1 r hr) a1 a2 (.of_bytes (by have := hv.2; rwa [List.flatMap_singleton] at this))

/-- **A call of `<E as Mul>::mul`** of the element at the frame's offset `p` and the element `y` at `b`, a constant, its result at `o`. -/
theorem LRun.mul (hmul : EMulSpec Si) (hSi : Si ≤ 32760) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! eMulLabel) {o p : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 p) (ho : 16 ≤ o ∧ o + 24 ≤ 74480)
    (hp : 16 ≤ p ∧ p + 24 ≤ 74480) {x y : E} (hx : ElemAt st.data.dmem (c.l + BitVec.ofNat 64 p) x) (hy : ConstAt c bl pv σc st.data (reg st.data .rdx) y.toBytes)
    (cont : ∀ st', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines bl sp' pf' pv σc st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16), (o, o + 24)] st.data σc st'.data → ElemAt st'.data.dmem (c.l + BitVec.ofNat 64 o) (x * y) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have fo := h.frameArg he hr hdf hSi ho.1 (by decide) ho.2
  have fp := h.frameArg he hr hdf hSi hp.1 (by decide) hp.2
  have hl : y.toBytes.length = 24 := rfl
  have hpre : EMulPre Si x y st.data := by
    unfold EMulPre
    rw [hdi, hsi]
    exact ⟨(h.callPre he hr hdf hSi).1.1, h.tablesAt he hr hdf hSi clmul_image (by decide), ⟨fp.2.1, by rw [List.flatMap_singleton]; exact hx.bytes⟩, ⟨hy.noWrap, by rw [List.flatMap_singleton]; exact hy.bytes⟩,
      fo.1, fo.2, fp.2, hy.noWrap, h.stackApart he hr hdf hSi hy.noWrap (by decide) fun q hq hs ↦ (hy.off q hq).1 (he.stk_ret (scratchRet_stk he.frameOk.1 hr (by have := he.frameOk.2; omega) hs))⟩
  refine Eventually.bind ((hmul x y).apply hpc hpre) fun st' ⟨h1, h2, hsv, hv, hs, hdf'⟩ ↦ ?_
  rw [hdi] at hv hs
  obtain ⟨a1, a2⟩ := h.wrote he hr hdf hSi ho.2 hsv.2 hs h2 (hdf'.trans hdf)
  exact cont st' h1 (fun r hr ↦ hsv.1 r hr) a1 a2 (.of_bytes (by have := hv.2; rwa [List.flatMap_singleton] at this))

/-- **A call of `mu_at`** on the element at the frame's offset `p`, its 16 weights at `o`. Its other end is a failed allocation. -/
theorem LRun.muAt (hmu : MuAtAt c.rt Si) (hSi : Si + muFrame + powersFrame ≤ 32760) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64)
    (hdf : st.data.df = false) (hpc : st.pc = Kraken.label! muAtLabel) {o p : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 p)
    (ho : 16 ≤ o ∧ o + 384 ≤ 74480) (hp : 16 ≤ p ∧ p + 24 ≤ 74480) (hop : o + 384 ≤ p ∨ p + 24 ≤ o) {x : E} (hx : ElemAt st.data.dmem (c.l + BitVec.ofNat 64 p) x)
    (hab : ∀ st', AllocAbort st' → Reaches st st' → R st')
    (cont : ∀ st' σ', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines bl sp' pf' pv σ' st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16), (o, o + 384)] st.data σ' st'.data →
      (ElemsAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 16 fun i ↦ (keccakInstanceWeights x).getD i 0) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hN : Si + muFrame + powersFrame ≤ 32760 := hSi
  have fo := h.frameArea he hr hdf (Si := Si + muFrame) hN ho.1 (by decide : 0 < 384) ho.2
  have fp := h.frameArea he hr hdf (Si := Si + muFrame) hN hp.1 (by decide : 0 < 24) hp.2
  obtain ⟨t1, t2⟩ := List.cons_subset.mp powers_image
  have t2 := t2 (List.mem_singleton_self _)
  have K1 := h.tableArea he hr hdf (Si := Si + muFrame) hN t1 (by decide : 0 < 4) (by decide)
  have K2 := h.tableArea he hr hdf (Si := Si + muFrame) hN t2 (by decide : 0 < 16) (by decide)
  have K3 := h.tableArea he hr hdf (Si := Si + muFrame) hN rmfe_image (by decide : 0 < 2112) (by rw [rmfe_emb.2.1]; decide)
  have hap : ∀ {t : Label × List UInt8} (_ : t ∈ proveImageAll.tables) {n : Nat} (_ : 0 < n) (_ : n ≤ t.2.length), Apart (c.l + BitVec.ofNat 64 o) 384 (addrOf t.1) n := fun {t} ht {n} h0 hn ↦ by
    have := h.frameTables he hr hdf ho.1 (by decide : 0 < 384) ho.2 (ts := [t]) (fun t' ht' ↦ by rw [List.mem_singleton.mp ht']; exact ht) (fun t' ht' ↦ by rw [List.mem_singleton.mp ht']; omega) t
      (List.mem_singleton_self _)
    exact this.imp_right fun h' ↦ Nat.le_trans (Nat.add_le_add_left hn _) h'
  obtain ⟨hrt, hcr, -⟩ := h.callPre he hr hdf hSi
  have hpre : MuAtPre c.rt Si σc (toF x) st.data :=
    { rt := hrt, df := hdf, rsp16 := hcr.1, got := h.gotAt he hr hdf hSi (by decide) (by decide), out := by rw [hdi]; exact fo
      outGot := by rw [hdi]; exact (h.lst he (r := 8) hr hdf).gotFrame ho.2
      xp := by rw [hsi]; exact fp
      x := by rw [hsi]; exact hx
      one := K1, oneBytes := (h.const he t1).bytes, spill := K2, spillBytes := (h.const he t2).bytes
      spill16 := (he.image.1.table _ t2).2, rmfe := K3
      emb := fun i hi ↦ by
        have hl := rmfe_emb
        have h3 := (h.const he rmfe_image).bytes (2048 + i) (by rw [hl.2.1]; rw [hl.2.2] at hi; omega)
        rw [show addrOf Layer.MuAt.rmfeLabel + 2048#64 = addrOf Layer.MuAt.rmfeLabel + BitVec.ofNat 64 2048 from rfl, add_add_ofNat]
        refine h3.trans (congrArg some ?_)
        rw [hl.2.2] at hi
        simp only [← hl.1, List.getElem_take, List.getElem_drop]
      outX := by
        rw [hdi, hsi]
        have e1 : (c.dc.base + BitVec.ofNat 64 o).toNat = c.dc.base.toNat + o := he.frameOk.1.base_add (show o < 74480 by omega)
        have e2 : (c.dc.base + BitVec.ofNat 64 p).toNat = c.dc.base.toNat + p := he.frameOk.1.base_add (show p < 74480 by omega)
        have e3 : c.dc.base = c.l := rfl
        rw [e3] at e1 e2
        unfold Apart
        omega
      outOne := by rw [hdi]; exact hap t1 (by decide) (by decide)
      outSpill := by rw [hdi]; exact hap t2 (by decide) (by decide)
      outRmfe := by rw [hdi]; exact hap rmfe_image (by decide) (by rw [rmfe_emb.2.1]; decide) }
  have hst : st = ⟨st.data, Kraken.label! muAtLabel⟩ := by rw [← hpc]
  have hrun := hmu σc (toF x) st.data hpre
  rw [← hst] at hrun
  refine (eventually_reaches hrun).bind fun st' ⟨h', hre⟩ ↦ ?_
  rcases h' with ⟨h1, h2, ⟨hsv, hdf', σ', hv, hF, hl⟩, hhk⟩ | h'
  swap
  · exact .done _ (hab st' h' hre)
  rw [hdi] at hv hF
  obtain ⟨a1, a2⟩ := h.after (bl' := bl) (D := fun _ ↦ False) he hr hdf hSi (Skip.Frame.of_base hF hhk) h2 hdf' (dr := [(0, 16), (o, o + 384)]) (List.mem_cons_self ..)
    (fun q hq ↦ hq.imp_right fun hq ↦ .inl <| by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), o + i, by omega, by simp, by simp only; omega, add_add_ofNat _ _ _⟩) (fun _ hq ↦ hq.elim)
    (fun _ hq ↦ hq.elim) (fun b hb ↦ .inl (hl ▸ hb)) (fun b hb ↦ .inl (hl ▸ hb)) (fun b hb ↦ ⟨hl ▸ (h.blocks b hb).1, .inl hb⟩) h.blApart
  refine cont st' σ' h1 (fun r hr ↦ hsv.1 r hr) a1 a2 fun i hi ↦ ?_
  obtain ⟨e, he1, he2⟩ := hv i hi
  have : toF ((keccakInstanceWeights x).getD i 0) = e := by
    rw [show (keccakInstanceWeights x).getD i 0 = e.toE from ?_]
    · rfl
    · rw [he2]
      exact (ProverAsm.Model.KeccakGkr.Clmul.muAt_eq x hi).symm
  show F192At _ _ _
  rw [this]
  exact he1

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.square
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.mul
