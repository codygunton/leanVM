module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Add
public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Calls
import ProverAsm.Runtime.Fragment
import ProverAsm.Bus.X64.Sret.Bufs
import ProverAsm.Heavy

/-!
# What the loop over the tables reads

`Src`: the frame's words, the spans, the powers and the three sides' forms that the loop reads, at a memory; `Src.keep`: they stay where the loop writes. `Nums`: the numbers, by which no check of the code fails. `form_call`: a call of `scaled`
with one of these forms.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Contract.Bus.TableInputs
open ProverAsm.Model.Bus.Balance (BusForm)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 4000

@[expose] public section

/-- **The data of the loop**: the addresses of the spans, of the columns' slices, of the powers and of the three sides' forms; the spans; the tables' heights; the number of columns; the forms; the weights. -/
structure LoopIn where
  spans : BitVec 64
  slices : BitVec 64
  pow : BitVec 64
  P : Nat → BitVec 64
  sta : Nat → Nat
  wid : Nat → Nat
  tau : Nat → Nat
  cols : Nat
  form : Nat → Nat → BusForm
  w : Nat → E

/-- The form of table `t` after side `n`. -/
def LoopIn.sum (L : LoopIn) (t : Nat) : Nat → BusForm
  | 0 => scaledForm (L.form 0 t) (L.w 0)
  | n + 1 => addForm (L.sum t n) (scaledForm (L.form (n + 1) t) (L.w (n + 1)))

/-- **The numbers**: each form has a coefficient for each column of its table, and few products; the spans are in the columns. -/
structure Nums (L : LoopIn) : Prop where
  size : ∀ l < 3, ∀ t < 6, (L.form l t).coeffs.size = L.wid t ∧ (L.form l t).prods.length ≤ 2 ^ 20
  pos : ∀ t < 6, 0 < L.wid t
  span : ∀ t < 6, L.sta t + L.wid t ≤ L.cols
  cols : L.cols < 2 ^ 50
  tau : ∀ t < 6, L.tau t < 2 ^ 64

/-- The frame's ranges that the loop writes. -/
abbrev loopW : List (Nat × Nat) := [(104, 120), (160, 168), (192, 200), (320, 392), (816, 824), (848, 872), (1344, 1416), (1680, 1696), (1712, 1784)]

/-- **What the loop reads**, at the memory `d`; `own` has the blocks. -/
structure Src (m0 : MachineData) (own : List (BitVec 64 × Nat)) (L : LoopIn) (d : DataMem) : Prop where
  lens : ∀ o ∈ [72, 136, 288], WordAt d (fr m0 o) 8 6
  three : WordAt d (fr m0 920) 8 3
  cols : WordAt d (fr m0 144) 8 L.cols
  p0 : WordAt d (fr m0 88) 8 (L.P 0).toNat
  p1 : WordAt d (fr m0 232) 8 (L.P 1).toNat
  p2 : WordAt d (fr m0 456) 8 (L.P 2).toNat
  pow0 : WordAt d (fr m0 464) 8 L.pow.toNat
  pow1 : WordAt d (fr m0 472) 8 (L.pow + BitVec.ofNat 64 24).toNat
  pow2 : WordAt d (fr m0 1256) 8 (L.pow + BitVec.ofNat 64 48).toNat
  spanp : WordAt d (fr m0 96) 8 L.spans.toNat
  slices : WordAt d (fr m0 120) 8 L.slices.toNat
  taus : ∀ t < 6, WordAt d (fr m0 (2008 + 8 * t)) 8 (L.tau t)
  spans : (L.spans, 96) ∈ own ∧ ∀ t < 6, WordAt d (L.spans + BitVec.ofNat 64 (16 * t)) 8 (L.sta t) ∧ WordAt d (L.spans + BitVec.ofNat 64 (16 * t + 8)) 8 (L.wid t)
  powers : (L.pow, 72) ∈ own ∧ EsAt d L.pow [L.w 0, L.w 1, L.w 2]
  arrays : ∀ l < 3, ∃ b ∈ own, b.1 = L.P l ∧ 432 ≤ b.2
  forms : ∀ l < 3, ∀ t < 6, ∃ cp pp, FormAt d (L.P l + BitVec.ofNat 64 (72 * t)) cp pp (L.form l t) ∧ Held own cp (24 * (L.form l t).coeffs.size) ∧ Held own pp (40 * (L.form l t).prods.length)

/-- The read-only data of `scaled`. -/
structure ScaledRo [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks rw : List (BitVec 64 × Nat)) (m0 : MachineData) : Prop where
  ro : RoAt S σ T pool wp tb cell sc blocks rw m0 (ProverAsm.Statement.tableRegions scaledTables)
  tables : ProverAsm.Statement.TablesAt m0 S scaledTables
  align : (addrOf ".LCPI334_0").toNat % 16 = 0
  got : ∀ r ∈ ProverAsm.Statement.tableRegions scaledTables, 0 < r.2 ∧ GotApart r.1 r.2

end

public section

theorem bytesAt_same {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (hs : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : BytesAt d' a bs := fun i hi ↦ (hs i hi).trans (h i hi)

/-- A form stays where its 72 bytes and its buffers do. -/
theorem formAt_keep {d d' : DataMem} {own : List (BitVec 64 × Nat)} {a cp pp : BitVec 64} {f : BusForm} {b : BitVec 64 × Nat} (h : FormAt d a cp pp f) (hs : OwnSame own d d') (hb : b ∈ own) (ha : ∀ i < 72, InRange b.1 b.2 (a + BitVec.ofNat 64 i))
    (hc : Held own cp (24 * f.coeffs.size)) (hp : Held own pp (40 * f.prods.length)) : FormAt d' a cp pp f := by
  obtain ⟨⟨⟨c1, u1, u2, u3, r1⟩, he⟩, ⟨⟨c2, v1, v2, v3, r2⟩, hq⟩, hk⟩ := h
  have w8 : ∀ n : UInt64, (LeanVM.Protocol.KeccakHash.wordBytes n).length = 8 := fun n ↦ by simp [LeanVM.Protocol.KeccakHash.wordBytes]
  have key : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 72 → BytesAt d (off a o) bs → BytesAt d' (off a o) bs := fun {o bs} ho hx ↦ bytesAt_same hx fun i hi ↦ by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs b hb _ (ha _ (by omega))
  have us : ∀ {o v : Nat}, o + 8 ≤ 72 → UsizeAt d (off a o) v → UsizeAt d' (off a o) v := fun {o v} ho hx ↦ ⟨hx.1, key (by rw [w8]; omega) hx.2⟩
  have u0 : ∀ {v : Nat}, UsizeAt d a v → UsizeAt d' a v := fun {v} hx ↦ by
    have := us (o := 0) (by omega) (show UsizeAt d (off a 0) v by unfold off; rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    unfold off at this
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have oo : ∀ x y, off (off a x) y = off a (x + y) := fun x y ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have buf : ∀ {p : BitVec 64} {n : Nat}, Held own p n → ∀ i < n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := fun {p n} hh i hi ↦ by
    obtain ⟨b', hb', rfl, hn⟩ := hh.resolve_left (by omega)
    exact hs b' hb' _ (inRange_lt' (by omega))
  rw [oo] at v2 v3
  refine ⟨⟨⟨c1, u0 u1, us (by omega) u2, us (by omega) u3, r1⟩, ProverAsm.Bus.X64.Sret.esAt_congr he fun i hi ↦ buf hc i (by rwa [Array.length_toList] at hi)⟩,
    ⟨⟨c2, us (by omega) v1, oo 24 8 ▸ us (by omega) v2, oo 24 16 ▸ us (by omega) v3, r2⟩, ProverAsm.Bus.X64.Sret.prodsAt_congr hq (buf hp)⟩, key (by rw [ProverAsm.Bus.X64.ProductsInto.E.toBytes_length]) hk⟩

theorem Src.keep {m0 : MachineData} {own : List (BitVec 64 × Nat)} {L : LoopIn} {d d' : DataMem} (h : Src m0 own L d) (hf : FrSame m0 loopW d d') (hs : OwnSame own d d') (hw : ∀ b ∈ own, NoWrap b.1 b.2) : Src m0 own L d' := by
  have blk : ∀ {p : BitVec 64} {z : Nat}, (p, z) ∈ own → ∀ {o v : Nat}, o + 8 ≤ z → WordAt d (p + BitVec.ofNat 64 o) 8 v → WordAt d' (p + BitVec.ofNat 64 o) 8 v := fun {p z} hm {o v} ho hx ↦ hx.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ hm _ (inRange_lt' (by simp only; omega))
  refine
    { lens := fun o ho ↦ hf.word ?_ ?_ (h.lens o ho), three := hf.word rfl (by omega) h.three, cols := hf.word rfl (by omega) h.cols, p0 := hf.word rfl (by omega) h.p0, p1 := hf.word rfl (by omega) h.p1, p2 := hf.word rfl (by omega) h.p2
      pow0 := hf.word rfl (by omega) h.pow0, pow1 := hf.word rfl (by omega) h.pow1, pow2 := hf.word rfl (by omega) h.pow2, spanp := hf.word rfl (by omega) h.spanp, slices := hf.word rfl (by omega) h.slices
      taus := fun t ht ↦ hf.word (by interval_cases t <;> rfl) (by omega) (h.taus t ht)
      spans := ⟨h.spans.1, fun t ht ↦ ⟨blk h.spans.1 (by omega) (h.spans.2 t ht).1, blk h.spans.1 (by omega) (h.spans.2 t ht).2⟩⟩
      powers := ⟨h.powers.1, ProverAsm.Bus.X64.Sret.esAt_congr h.powers.2 fun i hi ↦ hs _ h.powers.1 _ (inRange_lt' hi)⟩
      arrays := h.arrays
      forms := fun l hl t ht ↦ ?_ }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    omega
  · obtain ⟨cp, pp, hF, hc, hp⟩ := h.forms l hl t ht
    obtain ⟨b, hb, e, hz⟩ := h.arrays l hl
    have hw := hw b hb
    refine ⟨cp, pp, formAt_keep hF hs hb (fun i hi ↦ ?_) hc hp, hc, hp⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← e]
    exact inRange_lt' (by omega)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own base : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {L : LoopIn}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **A call of `scaled`** with side `l`'s form of table `t`, and its weight at 848. -/
theorem form_call (hsc : ScaledSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (Ro : ScaledRo S σ T pool wp tb cell sc blocks rw m0) (N : Nums L) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data)
    (hpc : st.pc = Kraken.label! scaledLabel) (hs : Reaches s0 st) (stop : ∀ st', Reaches st st' → Runtime.AllocAbort st' → R st') (hsub : ∀ b ∈ base, b ∈ own) (Z : Src m0 base L st.data.dmem) {l t : Nat} (hl : l < 3) (ht : t < 6)
    (r1 : reg st.data .rdi = fr m0 1344) (r2 : reg st.data .rsi = L.P l + BitVec.ofNat 64 (72 * t)) (r3 : reg st.data .rdx = fr m0 848) (hw : ∀ j < 3, WordAt st.data.dmem (fr m0 (848 + 8 * j)) 8 (lim (L.w l) j).toNat)
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (cp' pp' : BitVec 64), KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (formBlocks cp' (L.wid t) pp' (L.form l t).prods.length ++ own) st'.data →
      After m0 rw s0 st scaledLabel [(1344, 1416)] own st' → FrWords m0 st'.data.dmem 1344 (formWords (L.wid t) cp' (L.form l t).prods.length pp' (L.form l t).prods.length (scaledForm (L.form l t) (L.w l)).constant) →
      FormData st'.data.dmem (L.form l t).prods.length cp' pp' (scaledForm (L.form l t) (L.w l)) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨cp, pp, hF, hc, hp⟩ := Z.forms l hl t ht
  obtain ⟨b, hb, e, hz⟩ := Z.arrays l hl
  obtain ⟨-, wb, -, -, -, -⟩ := own_live h (hsub b hb)
  obtain ⟨n1, n2⟩ := inRange_part (o := 72 * t) (n := 72) wb (by omega) (by omega)
  rw [e] at n1 n2
  have up : ∀ {p : BitVec 64} {n : Nat}, Held base p n → Held own p n := fun hh ↦ hh.imp id fun ⟨b, hb, h⟩ ↦ ⟨b, hsub b hb, h⟩
  have hn := (N.size l hl t ht).1
  have h0 := N.pos t ht
  have wf := (frame_range H (o := 848) (n := 24) (by omega) (by omega)).1
  have hE : EsAt st.data.dmem (fr m0 848) [L.w l] := ⟨wf, by
    have := const_bytes (c := L.w l) wf fun j hj ↦ by rw [← fr_add]; exact hw j hj
    simpa using this⟩
  have := scaled_step H (R := R) hsc hSr h hpc hs stop Ro.ro Ro.tables Ro.align Ro.got r1 r2 r3 ⟨b, hsub b hb, fun q hq ↦ e ▸ n2 q hq⟩ n1 hF (up hc) (up hp) hE (by omega)
  rw [hn] at this
  exact this cont

end

#guard_axioms form_call

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
