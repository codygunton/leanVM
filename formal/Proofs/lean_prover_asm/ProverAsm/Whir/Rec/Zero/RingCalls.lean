module

public import ProverAsm.Whir.Rec.Zero.LayPatterns
public import ProverAsm.Whir.Rec.Zero.RingsMem
public import ProverX64V3Clmul.Mle.EqTabSer.Around
public import ProverX64V3Clmul.BitFold.Spec
public import ProverAsm.Whir.Rec.Commit.EqParts
public import ProverAsm.Whir.Rec.Commit.Vals
import ProverAsm.Whir.Open.RingTerms.Tables
import ProverAsm.Whir.Rec.Commit.Copy
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Heavy

/-!
# The callees that make a ring's tables (x86-64)

`eqSer_call`: `eq_table_serial(&mut out, point)` with `out` in the frame and the point in a held block: a new held block with the table. `foldNew_call`: `BitFold::new(&mut out, weights)` with both in the frame: two new held blocks.
A refused allocation inside either ends the run at a named stop.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverX64V3Clmul.Mle.EqTabSer (EqTableSerialSpec TabPre TabPost Area)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.EqEval (spillWord)
open ProverX64V3Clmul.BitFold (NewPre newLabel newStack new_ends_out chunkCounts)
open ProverX64V3Clmul.Runtime (AllocAbort)

set_option linter.unusedSectionVars false

@[expose] public section

/-- `eq_table_serial`. -/
abbrev eqSerL : Label := ProverX64V3Clmul.Field.MultilinearEqTableSerial.entryLabel

end

public section

theorem eqSer_callee : eqSerL ∈ recCallees := callee_mem 1291 (by decide +kernel) (by decide +kernel)
theorem foldNew_callee : newLabel ∈ recCallees := callee_mem 1309 (by decide +kernel) (by decide +kernel)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {k kb : Nat} {st s0 : MachineState} {R : MachineState → Prop} {own own1 : List (BitVec 64 × Nat)} {d1 : DataMem} {L : List (Nat × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc
local notation "Mid'" => Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own1

/-- **The state after a call into the runtime that writes `n` bytes of the frame at `o`** and hands out the blocks `new`. -/
theorem mid_rt (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S) (hM : Mid' (recFrame + 8) σ' lines own L st.data) {o n : Nat} (ho : o + n + 48 ≤ recFrame)
    {m' : MachineData} {σ2 : RtState} {new : List (BitVec 64 × Nat)} (hR : RtPost rt Sr σ' σ2 (InRange (fr m0 o) n) st.data m') (hsp : rspOf m' = rspOf st.data + 8#64) (hdf : m'.df = false) (hlive : ∀ b, b ∈ σ2.live ↔ b ∈ new ∨ b ∈ σ'.live)
    (hno : ∀ q, InRange (fr m0 o) n q → ¬ σ2.own q) (hnew : ∀ b ∈ new, 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (st.data.dmem.get? q).isNone) (hnd : new.Nodup) :
    Mid' recFrame σ2 lines (new ++ own) (L ++ [(o, o + n)]) m' ∧ ∀ b ∈ new, b ∉ own := by
  have hk := hM.kept
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨-, -, -, f4⟩ := slot_region H hAr hk (by decide) hSr ho
  have hfresh : ∀ b ∈ new, b ∉ own := fun b hb hx ↦ by
    have hq := inRange_self (a := b.1) (hnew b hb).1
    exact hk.own_rt hx hq (((hnew b hb).2 _ hq).imp id .inl)
  have hk2 : Kept' recFrame taken a.ps m0 σ2 lines (new ++ own) m' := by
    refine hk.rtCall (old := []) (new := new) H (by omega) hSr hR (rsp_back H hk hS hsp) hdf (fun b ↦ ?_) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun q hq ↦ (f4 q hq).2.2.2.2.1) (fun q hq hx ↦ absurd hx (hno q hq)) (fun _ h ↦ h.elim)
      (fun b hb ↦ .inr fun q hq ↦ ((hnew b hb).2 q hq).imp_right .inl) (fun b hb ↦ ?_) (List.nodup_append.mpr ⟨hnd, own_nodup hk.own hk.la, fun b hb c hc e ↦ hfresh b hb (e ▸ hc)⟩)
    · rw [hlive b]
      simp only [List.not_mem_nil, not_false_eq_true, and_true]
      tauto
    · exact (List.mem_append.mp hb).elim .inr fun h ↦ .inl ⟨h, List.not_mem_nil⟩
  refine ⟨⟨⟨hk2, hM.frame.trans (frSame_rt H hAr hk hSr hR fun o' ho' hq ↦ ?_), hM.same.trans (ownSame_rt H hk (by omega) hSr hR hM.sub fun b hb q hq hg ↦ (f4 q hg).2.2.2.1 ⟨b, hM.sub b hb, hq⟩), fun b hb ↦ List.mem_append_right _ (hM.sub b hb)⟩,
    fun q hq ↦ (ps_same_rt H hk (by decide) hSr hR (fun q hq hg ↦ (f4 q hg).2.1 hq) _ (List.mem_singleton_self _) q hq).trans (hM.state q hq)⟩, hfresh⟩
  obtain ⟨i, hi, he⟩ := slot_of hq
  have hr := H.rsp
  have e1 := H.slot_nat hAr.wrap (F := recFrame) (by omega) ho'
  have e2 := H.slot_nat hAr.wrap (F := recFrame) (by omega) (o := o + i) (by omega)
  rw [he, e2] at e1
  exact ⟨_, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩

/-- **`eq_table_serial`'s constants** at a cut. -/
theorem ser_consts (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) {m : MachineData} (hk : Kept' (recFrame + 8) taken a.ps m0 σ' lines own m) {Se : Nat} (hSe : Se + 64 + (recFrame + 8) ≤ S) :
    WordAt m.dmem (addrOf oneConst) 16 1 ∧ Area Se σ' m (addrOf oneConst) 16 ∧ WordAt m.dmem (addrOf spill32) 32 spill32Word ∧ (addrOf spill32).toNat % 32 = 0 ∧ Area Se σ' m (addrOf spill32) 32 ∧
      WordAt m.dmem (addrOf spill16) 16 spillWord ∧ (addrOf spill16).toNat % 16 = 0 ∧ Area Se σ' m (addrOf spill16) 16 := by
  have H := home_of hE hI htb
  have R : RoAt S σ T pool wp tb cell sc taken a.ps m0 (tableRegions eqTabs) := ((ro_of hE hI).sub eqRo_sub).sub fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have hcp : CalleesPre S σ T pool wp tb cell recTables _ m0 := hE.pre.2.2.2.2.1
  obtain ⟨-, -, htab, -⟩ := hcp
  have htabs : TablesAt m (Se + 64) eqTabs := R.tablesAt H hk (by omega) hSe fun t ht ↦ htab t (eqTabs_sub t ht)
  have area : ∀ {l : Label} {bs : List UInt8} {n : Nat}, (l, bs) ∈ eqTabs → n ≤ bs.length → Area Se σ' m (addrOf l) n := fun {l bs n} hm hn ↦ by
    have hr : ((addrOf l, bs.length) : BitVec 64 × Nat) ∈ tableRegions eqTabs := List.mem_map.mpr ⟨_, hm, rfl⟩
    obtain ⟨o1, o2⟩ := R.offStack H hk (by omega) hSe hr
    have hq := fun i (hi : i < n) ↦ R.now H hk ⟨_, hr, inRange_lt' (show i < bs.length by omega)⟩
    refine ⟨fun i hi ↦ (hq i hi).2.1, Nat.le_trans (Nat.add_le_add_left hn _) o1, ?_, fun i hi ↦ (hq i hi).2.2.1⟩
    show Apart (rspOf m - BitVec.ofNat 64 (Se + 64)) (Se + 64 + 8) (addrOf l) n
    unfold Apart at o2 ⊢
    simp only at o2
    omega
  have m1 : (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", [1, 0, 0].flatMap LeanVM.Protocol.KeccakHash.wordBytes) ∈ eqTabs := by simp [eqTabs]
  have m2 : (".LCPI758_0", shuffleA ++ shuffleA) ∈ eqTabs := by simp [eqTabs]
  have m3 : (".LCPI758_1", shuffleA) ∈ eqTabs := by simp [eqTabs]
  have l1 : ([1, 0, 0].flatMap LeanVM.Protocol.KeccakHash.wordBytes).length = 24 := by decide
  have l2 : (shuffleA ++ shuffleA).length = 32 := by decide
  have l3 : shuffleA.length = 16 := by decide
  have w2 := ProverX64V3Clmul.Mle.MleEval.tableWord htabs m2
  have w3 := ProverX64V3Clmul.Mle.MleEval.tableWord htabs m3
  rw [show ProverX64V3Clmul.Mle.MleEval.bytesVal (shuffleA ++ shuffleA) = spill32Word by decide +kernel, l2, show tableAlign ".LCPI758_0" = 32 by decide] at w2
  rw [show ProverX64V3Clmul.Mle.MleEval.bytesVal shuffleA = spillWord by decide +kernel, l3, show tableAlign ".LCPI758_1" = 16 by decide] at w3
  refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, area m1 (by rw [l1]; decide), w2.1, w2.2.1, area m2 (by rw [l2]), w3.1, w3.2.1, area m3 (by rw [l3])⟩
  have hb : ∀ i (h : i < 16), ([1, 0, 0].flatMap LeanVM.Protocol.KeccakHash.wordBytes)[i]'(Nat.lt_trans h (by decide)) = UInt8.ofNat (1 / 256 ^ i) := by clear * -; decide
  rw [show addrOf oneConst = (Kraken.label! ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51").toBitVec from rfl, (htabs _ m1).1.1 i (by rw [l1]; omega), hb i hi]

/-- **A call of `eq_table_serial`**: the point `z` is in the held block `b` from byte `e` on, the table's `Vec` goes to word `o` of the frame. -/
theorem eqSer_call {Se : Nat} (hspec : EqTableSerialSpec rt Se) (hSe : Se + 64 + (recFrame + 8) ≤ S) (h152 : 152 ≤ Se) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hM : Mid' (recFrame + 8) σ' lines own L st.data) (hpc : st.pc = Kraken.label! eqSerL) (hr : Reaches s0 st) {o e : Nat} {b : BitVec 64 × Nat} {z : List E} (ho : o + 24 + 48 ≤ recFrame) (hb : b ∈ own) (he : e + 24 * z.length ≤ b.2) (hz0 : 0 < z.length) (h59 : z.length < 59)
    (hz : ∀ i (hi : i < z.length), EAt st.data.dmem (off (off b.1 e) (24 * i)) z[i]) (hdi : reg st.data .rdi = fr m0 o) (hsi : reg st.data .rsi = off b.1 e) (hdx : reg st.data .rdx = BitVec.ofNat 64 z.length) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2 buf, Mid' recFrame σ2 lines ((buf, 24 * 2 ^ z.length) :: own) (L ++ [(o, o + 24)]) st'.data → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      FrWords m0 o [2 ^ z.length, buf.toNat, 2 ^ z.length] st'.data → VecOfAt st'.data.dmem (fr m0 o) buf 24 8 (EAt st'.data.dmem) (eqTable z).toList → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hk := hM.kept
  have hfs : ProverX64V3Clmul.Mle.EqTabSer.frameSize = 64 := rfl
  obtain ⟨f1, f2, f3, f4⟩ := slot_region H hAr hk (by decide) hSe ho
  obtain ⟨p1, p2, p3, p4⟩ := part H hk hb he
  have offa : ∀ {x : BitVec 64} {n : Nat}, NoWrap x n → (∀ q, InRange x n q → ¬ scratchRet st.data (Se + 64) q) → (n = 0 → Apart x n (rspOf st.data - BitVec.ofNat 64 (Se + 64)) (Se + 64 + 8)) → Apart (rspOf st.data - BitVec.ofNat 64 (Se + 64)) (Se + 64 + 8) x n := fun h1 h2 h3 ↦ by
    have := (offStack_of H hk (by omega) hSe h1 h2 h3).2
    unfold Apart at this ⊢
    omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := ser_consts hE hI htb hk hSe
  have hown : ∀ q, InRange (off b.1 e) (24 * z.length) q → ¬ σ'.own q := fun q hq hx ↦ hk.own_rt hb (p3 q hq) (.inl hx)
  have hpre : TabPre rt Se σ' z st.data := {
    rt := hk.rtPre H (by omega) hSe
    df := hk.rule H (by decide) (by omega)
    hS := h152
    len := h59
    rdx := hdx
    rAt := by rw [hsi]; exact fun i hi ↦ eAt_words (hz i hi)
    rA := by rw [hsi]; exact ⟨p1, p2, offa p2 (fun q hq hx ↦ p4 q hq (stk_ret H (hk.callee_ret H (by omega) hSe hx))) fun h ↦ absurd h (by omega), fun i hi ↦ hown _ (inRange_lt' hi)⟩
    out := by rw [hdi]; exact ⟨f2, f1, offa f1 (fun q hq ↦ (f4 q hq).1) fun h ↦ absurd h (by decide), fun i hi ↦ (f4 _ (inRange_lt' hi)).2.2.1⟩
    one := c1
    oneA := c2
    s32 := c3
    s32Al := c4
    s32A := c5
    s16 := c6
    s16Al := c7
    s16A := c8 }
  have h := hspec σ' z _ hpre
  rw [← hpc] at h
  refine (eventually_reaches h).bind fun st2 ⟨h, hr2⟩ ↦ ?_
  rcases h with ⟨hpc2, hsp, hQ⟩ | ha
  swap
  · exact .done _ (stop st2 (rec_sub eqSer_callee hr hpc hr2 ha))
  obtain ⟨hdf, buf, σ2, hR, hlive, hsrc, hno, hb0, hb8, w0, w8, w16, hval⟩ := hQ.around hpre (by rw [hdi]; exact f3)
  rw [hdi] at hR hno w0 w8 w16
  have hN : 0 < 24 * 2 ^ z.length := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hpw : 2 ^ z.length < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) h59
  obtain ⟨hM2, -⟩ := mid_rt H hAr hSe hM ho (new := [(buf, 24 * 2 ^ z.length)]) hR hsp hdf (fun b ↦ by rw [hlive]; simp) hno (fun b hb ↦ by obtain rfl := List.mem_singleton.mp hb; exact ⟨hN, hsrc⟩) (List.nodup_singleton _)
  have hlen : (eqTable z).toList.length = 2 ^ z.length := by rw [Array.length_toList, ProverAsm.Mle.eqTable_size]
  have hl2 := hM2.kept.la.2.2 _ (hM2.kept.own.live _ List.mem_cons_self)
  refine cont st2 σ2 buf hM2 hpc2 hR.1.1 (words3 w0 (by unfold FrWord; rw [fr_off]; exact w8) (by unfold FrWord; rw [fr_off]; exact w16)) ?_ (hr.trans hr2)
  refine ⟨⟨2 ^ z.length, ProverAsm.Bus.X64.usizeAt_of_wordAt w0 (by omega), Nat.le_of_eq hlen, by omega⟩, ProverAsm.Bus.X64.usizeAt_of_wordAt w8 buf.isLt, by rw [hlen]; exact ProverAsm.Bus.X64.usizeAt_of_wordAt w16 (by omega), hb0, hb8, by rw [hlen]; exact hl2.2.1, fun i hi ↦ ?_⟩
  rw [hlen] at hi
  have h1 := eAt_bytes (hval i hi)
  have hs : i < (eqTable z).size := by rwa [ProverAsm.Mle.eqTable_size]
  rw [← ProverAsm.Mle.eqTable_getD z hi, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs, Option.getD_some, ← Array.getElem_toList] at h1
  exact h1

/-- **A call of `BitFold::new`**: the weights `ws` are at word `q` of the frame, the result goes to the 56 bytes at word `o`. `t` and `N`: the blocks of the byte tables and of the nibble tables. -/
theorem foldNew_call (hp : Placed ProverX64V3Clmul.Field.BitFoldNew.code kb) (hmal : MallocSpec rt Sr) (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8)
    (hSr : newStack Sr + (recFrame + 8) ≤ S) (hM : Mid' (recFrame + 8) σ' lines own L st.data) (hpc : st.pc = Kraken.label! newLabel) (hr : Reaches s0 st) {o q : Nat} {ws : Array E} {nc : Nat} (ho : o + 56 ≤ q) (hq : q + 24 * ws.size + 48 ≤ recFrame)
    (hrow : ws.size = 8 * nc ∧ nc ∈ chunkCounts) (hws : EsAt st.data.dmem (fr m0 q) ws.toList) (hdi : reg st.data .rdi = fr m0 o) (hsi : reg st.data .rsi = fr m0 q) (hdx : reg st.data .rdx = BitVec.ofNat 64 ws.size) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2 t N, Mid' recFrame σ2 lines ((N, 64 * (24 * nc)) :: (t, 24 * 259 * nc) :: own) (L ++ [(o, o + 56)]) st'.data → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      BitFoldAt st'.data.dmem (fr m0 o) ws → foldBlocks st'.data.dmem (fr m0 o) = [(t, 24 * 259 * nc), (N, 64 * (24 * nc))] → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have hk := hM.kept
  have hlen : ws.toList.length = ws.size := Array.length_toList
  have hnc0 : 0 < nc := by
    rcases Nat.eq_zero_or_pos nc with h | h
    · rw [h] at hrow; exact absurd hrow.2 (by decide)
    · exact h
  have hnc : ws.toList.length / 8 = nc := by omega
  obtain ⟨f1, f2, f3, f4⟩ := slot_region H hAr hk (by decide) hSr (o := o) (k := 56) (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := slot_region H hAr hk (by decide) hSr (o := q) (k := 24 * ws.size) (by omega)
  obtain ⟨n1, n2⟩ := frame_nat H hk hS (o := o) (by omega)
  obtain ⟨n3, -⟩ := frame_nat H hk hS (o := q) (by omega)
  have offs : ∀ {x : BitVec 64} {n : Nat}, 0 < n → NoWrap x n → (∀ p, InRange x n p → ¬ scratchRet st.data (newStack Sr) p ∧ ¬ σ'.own p) → ProverX64V3Clmul.BitFold.OffStack σ' st.data (newStack Sr) x n := fun h0 h1 h2 ↦
    ⟨h1, (offStack_of H hk (by omega) hSr h1 (fun p hp ↦ (h2 p hp).1) fun h ↦ absurd h (by omega)).2, fun i hi ↦ (h2 _ (inRange_lt' hi)).2⟩
  have hpre : NewPre rt Sr σ' ws.toList st.data := by
    refine ⟨hk.rtPre H (by omega) hSr, hk.df, (hk.rule H (by decide) (by omega)).1, by rw [hdx, hlen, nat64 (by omega)], hsi ▸ hws.2, ?_, hdi ▸ f2, hdi ▸ offs (by decide) f1 (fun p hp ↦ ⟨(f4 p hp).1, (f4 p hp).2.2.1⟩), hdi ▸ f3, ?_⟩
    · rw [hsi, hlen]
      exact offs (by omega) g1 fun p hp ↦ ⟨(g4 p hp).1, (g4 p hp).2.2.1⟩
    · rw [hdi, hsi]
      have := H.rsp
      unfold Apart
      have e : (fr m0 o).toNat + 56 ≤ (fr m0 q).toNat := by omega
      exact .inl e
  refine (eventually_reaches (show Eventually (step1 Host.exe) _ st from hpc ▸ new_ends_out hp hmal hset hcpy hpre)).bind fun st2 ⟨h, hr2⟩ ↦ ?_
  rcases h with ⟨hpc2, hsp, hQ⟩ | ⟨-, hx⟩ | hx
  · obtain ⟨-, -, hdf, σ2, t, N, hR, hno, ht8, hT, hN, hlv, ⟨w0, w1, w2, w3, w4, w5, w6⟩, ht, hn⟩ := hQ
    rw [hdi] at hR w0 w1 w2 w3 w4 w5 w6
    rw [hnc] at hT hN hlv w0 w2 w3 w5 w6 ht hn
    rw [Array.toArray_toList] at ht hn
    have src : ∀ {p : BitVec 64} {n : Nat}, Handed (newStack Sr) σ' σ2 (fun _ ↦ False) st.data st2.data p n → ∀ x, InRange p n x → σ'.own x ∨ (st.data.dmem.get? x).isNone := fun {p n} h x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
      exact (h.2.2 i hi).1.imp_right fun h ↦ h.resolve_right id
    have hnoOut : ∀ x, InRange (fr m0 o) 56 x → ¬ σ2.own x := fun x hx hy ↦ (hno x hy).elim (f4 x hx).2.2.1 fun h ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
      have : (st.data.dmem.get? (fr m0 o + BitVec.ofNat 64 i)).isSome := f2 i hi
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      cases this
    have hn0 : 0 < 64 * (24 * nc) := by omega
    have ht0 : 0 < 24 * 259 * nc := by omega
    have hlv : σ2.live = (N, 64 * (24 * nc)) :: (t, 24 * 259 * nc) :: σ'.live := hlv
    have hne : (N, 64 * (24 * nc)) ≠ (t, 24 * 259 * nc) := fun he ↦ by
      have h2 := hR.2.2.1.2.1
      unfold LiveDisjoint at h2
      rw [hlv] at h2
      have h3 := (List.pairwise_cons.mp h2).1 _ List.mem_cons_self
      have e1 := (Prod.mk.inj he).2
      omega
    obtain ⟨hM2, -⟩ := mid_rt H hAr hSr hM (o := o) (n := 56) (by omega) (new := [(N, 64 * (24 * nc)), (t, 24 * 259 * nc)]) hR hsp hdf (fun b ↦ by rw [hlv]; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto) hnoOut
      (fun b hb ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨hn0, src hN⟩
        · exact ⟨ht0, src hT⟩) (List.nodup_cons.mpr ⟨fun h ↦ hne (List.mem_singleton.mp h), List.nodup_singleton _⟩)
    have lN := hM2.kept.la.2.2 _ (hM2.kept.own.live _ List.mem_cons_self)
    have lT := hM2.kept.la.2.2 _ (hM2.kept.own.live _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hs8 : ws.size / 8 = nc := by omega
    have bT : 24 * 259 * nc < 2 ^ 61 := lT.2.2.2.1
    have hf : BitFoldAt st2.data.dmem (fr m0 o) ws := by
      refine ⟨⟨t, ⟨⟨nc, w0, by rw [List.length_replicate, hs8], by omega⟩, w1, by rw [List.length_replicate, hs8]; exact w2, lT.2.2.1, ht8, by rw [List.length_replicate, hs8]; exact lT.2.1, fun _ _ ↦ trivial⟩, ProverAsm.Whir.Open.RingTerms.lookup_at (by rw [hs8]; exact ht)⟩,
        ⟨N, ⟨⟨24 * nc, w3, by rw [List.length_replicate, hs8], by omega⟩, ?_, ?_, lN.2.2.1, Nat.mod_one _, by rw [List.length_replicate, hs8]; exact lN.2.1, fun _ _ ↦ trivial⟩, ProverAsm.Whir.Open.RingTerms.nibble_at (by rw [hs8]; exact hn)⟩, by rw [hs8]; exact w6⟩
      · rw [off_off]; exact w4
      · rw [List.length_replicate, hs8, off_off]; exact w5
    refine cont st2 σ2 t N hM2 hpc2 hR.1.1 hf ?_ (hr.trans hr2)
    unfold foldBlocks blkAt
    rw [off_off, usize_word w0, usize_word w1, usize_word w3, usize_word w4, ite_eq_right (by omega), ite_eq_right (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · exact absurd (show ws.toList.length = 8 * (ws.toList.length / 8) ∧ ws.toList.length / 8 ∈ chunkCounts by rw [hnc]; exact ⟨by omega, hrow.2⟩) hx
  · obtain ⟨s, hs, _, _, _, _, he⟩ := hx
    simp only [ProverX64V3Clmul.BitFold.nullCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
    have ha : AllocAbort st2 := by rcases hs with rfl | rfl <;> exact .of_raw he.1 he.2
    exact .done _ (stop st2 (rec_sub foldNew_callee hr hpc hr2 ha))

end

#guard_axioms mid_rt
#guard_axioms ser_consts
#guard_axioms eqSer_call
#guard_axioms foldNew_call

end

end ProverAsm.Whir.Rec.Zero
