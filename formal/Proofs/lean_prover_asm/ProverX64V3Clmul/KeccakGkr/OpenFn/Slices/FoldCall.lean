module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Alloc
public import ProverX64V3Clmul.BitFold.Spec
import ProverX64V3Clmul.Runtime.HoleCalls
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
import ProverAsm.Heavy

/-!
# `open`'s call of `BitFold::new` (x86-64)

- `BitFoldAbort`: `BitFold::new`'s contract with its one failure, a refused allocation; `bitFold_abort`: from the contracts of the C library;
- `AtCall.bitFold`: the call on the `256` weights of a block of the run: the two tables are new blocks, their `Vec`s in the frame.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Commit (UsizeAt off)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Runtime (AllocAbort holeRt withHole HoleFree)
open ProverX64V3Clmul.BitFold (NewPre NewOut newLabel newStack tableBytes entryBytes)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **`BitFold::new` on `256` weights**: it returns with its tables and leaves the hole alone, or an allocation was refused. -/
def BitFoldAbort [Host] (rt : Runtime) (S : Nat) : Prop := ∀ σ (ws : List E) m, ws.length = 256 → NewPre rt S σ ws m → Eventually (step1 Host.exe)
  (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ NewOut rt S σ ws m st.data ∧ HoleKept m st.data) ∨ AllocAbort st) ⟨m, Kraken.label! newLabel⟩

end

public section

section
variable [Host] {S kb : Nat} {rt : Runtime}

theorem bitFold_abort (hp : Placed ProverX64V3Clmul.Field.BitFoldNew.code kb) (hmal : MallocSpec rt S) (hset : MemsetSpec rt S) (hcpy : MemcpySpec rt S) : BitFoldAbort rt S := fun σ ws m hl hpre ↦ by
  have hn : ∀ q, HoleFree m.dmem q → (m.dmem.get? q).isNone := fun _ h ↦ h.2
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := hpre
  have hpre' : NewPre (holeRt rt m.dmem) S (withHole σ m.dmem) ws m := by
    have hsl : (ws.flatMap E.toBytes).length = 24 * ws.length := ProverAsm.Bus.X64.LayoutTables.esBytes_length ws
    refine ⟨ProverX64V3Clmul.Runtime.rtPre_withHole p1, p2, p3, p4, p5, ⟨p6.1, p6.2.1, fun i hi ↦ ProverX64V3Clmul.Runtime.not_own_withHole hn ?_ (p6.2.2 i hi)⟩, p7, ⟨p8.1, p8.2.1, fun i hi ↦ ProverX64V3Clmul.Runtime.not_own_withHole hn (p7 i hi) (p8.2.2 i hi)⟩, p9, p10⟩
    have := p5 i (by omega)
    unfold off
    rw [this]; rfl
  refine (ProverX64V3Clmul.BitFold.new_ends_out hp (ProverX64V3Clmul.Runtime.malloc_hole hmal) (ProverX64V3Clmul.Runtime.memset_hole hset) (ProverX64V3Clmul.Runtime.memcpy_hole hcpy) hpre').mono fun st h ↦ ?_
  rcases h with ⟨h1, h2, h3, h4, h5, σ', T, N, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ | ⟨-, h⟩ | h
  · obtain ⟨σ1, rfl, h6', hh⟩ := ProverX64V3Clmul.Runtime.rtPost_unhole h6 hn
    have unh : ∀ {p : BitVec 64} {n : Nat}, Handed (newStack S) (withHole σ m.dmem) (withHole σ1 m.dmem) (fun _ ↦ False) m st.data p n → Handed (newStack S) σ σ1 (fun _ ↦ False) m st.data p n := fun h ↦
      ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.elim (fun h ↦ h.imp_right fun h ↦ .inl h.2) .inr, fun ho ↦ (h.2.2 i hi).2.1 (.inl ho), (h.2.2 i hi).2.2⟩⟩
    refine .inl ⟨h1, h2, ⟨h3, h4, h5, σ1, T, N, h6', fun q hq ↦ (h7 q (.inl hq)).elim (fun h ↦ h.imp_right fun h ↦ h.2) .inr, h8, unh h9, unh h10, h11, h12, h13, h14⟩, fun q hq hu ↦ hh q ⟨hq, hu⟩⟩
  · exact absurd (by rw [hl]; exact ⟨rfl, by decide⟩) h
  · exact .inr ((h.alloc ProverX64V3Clmul.BitFold.nullCalls_exits).elim .of_alloc fun h ↦ .of_raw h.1 h.2)

end

section
variable [Host] {k S Si i : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop}

/-- **A call of `BitFold::new`** on the `256` weights `ws` at the start of the block `b`, its result at the frame's offset `o`. -/
theorem AtCall.bitFold (hbf : BitFoldAbort c.rt Si) (hS : Fits c (newStack Si)) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp pf pv σ newLabel (i + 1) st) (hi : (i, some newLabel) ∈ callsIn openCode 0 openCode.length)
    {ws : List E} (hl : ws.length = 256) {o : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 56 ≤ 840) {b : Region} (hb : b ∈ bl) (hsz : 6144 ≤ b.2) (hsi : reg st.data .rsi = b.1)
    (hdx : reg st.data .rdx = BitVec.ofNat 64 256) (hat : BytesAt st.data.dmem b.1 (ws.flatMap E.toBytes))
    (cont : ∀ st' σ' T N, AtL k c lines ((N, 49152) :: (T, 198912) :: bl) sp pf pv σ' (i + 1) st' → Kp c σ [(0, 16), (o, o + 56)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' →
      FWs c st'.data.dmem [(o, 32), (o + 8, T), (o + 16, 32), (o + 24, 768), (o + 32, N), (o + 40, 768), (o + 48, 32)] →
      (∀ e < 768, ∀ h < 2, ∀ i < 32, st'.data.dmem.get? (N + BitVec.ofNat 64 (64 * e + 32 * h + i)) = some ((ProverAsm.Mle.bitFoldNew ws.toArray).nibbles e h i)) → BlSame bl st.data.dmem st'.data.dmem → Reaches s st' →
      Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  obtain ⟨hpre, hcr, hS'⟩ := H.run.callPre he H.rsp H.df hS
  have L := H.run.lst he H.rsp H.df
  have hfr := he.frameOk.1
  have hbr := H.run.block_reg he hb
  have hnwO : NoWrap (c.l + BitVec.ofNat 64 o) 56 := by
    have h1 := hfr.top
    have h2 : (c.dc.base + BitVec.ofNat 64 o).toNat = c.dc.base.toNat + o := hfr.base_add (show o < 840 by omega)
    have h3 : openK.fsz = 840 := rfl
    unfold NoWrap
    show (c.dc.base + BitVec.ofNat 64 o).toNat + 56 ≤ 2 ^ 64
    omega
  have hfo := H.run.frame_area he H.rsp H.df hS ho (n := 56) ho'
  have hfb := H.run.block_area he H.rsp H.df hS hb hsz
  have hnwS : NoWrap (rspOf st.data - BitVec.ofNat 64 (newStack Si)) (newStack Si + 8) := by
    have h1 := hpre.1.1
    have h2 := hpre.1.2.1
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have area : ∀ {a : BitVec 64} {n : Nat}, 0 < n → NoWrap a n → (∀ i < n, ¬scratchRet st.data (newStack Si) (a + BitVec.ofNat 64 i)) → (∀ i < n, ¬σ.own (a + BitVec.ofNat 64 i)) → ProverX64V3Clmul.BitFold.OffStack σ st.data (newStack Si) a n := fun h0 h1 h2 h3 ↦
    ⟨h1, apart_of_off hnwS h1 (Nat.succ_pos _) h0 fun q a1 a2 ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange a2
      exact h2 i hi a1, h3⟩
  have hpre' : NewPre c.rt Si σ ws st.data := by
    refine ⟨hpre, H.df, hcr.1, by rw [hdx, hl]; rfl, by rw [hsi]; exact hat, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsi, hl]; exact area (by decide) hfb.2.1 hfb.2.2.1 fun i hi ↦ (hfb.2.2.2.2 i hi).1
    · rw [hdi]; exact hfo.1
    · rw [hdi]; exact area (by decide) hnwO hfo.2.2.1 fun i hi ↦ (hfo.2.2.2.2 i hi).1
    · rw [hdi]; exact hfo.2.2.2.1
    · rw [hdi, hsi, hl]
      refine ProverX64V3Clmul.KeccakGkr.Prove.apart_of_bytes (by decide) (by decide) fun i hi hin ↦ ?_
      obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
      have hj : j < 56 := hj
      rw [Prove.add_add_ofNat] at e
      refine (H.run.block_off he hb (inRange_of_lt b.1 (show i < b.2 by omega))).1 ?_
      rw [e]
      exact he.stk_ret (hfr.frame_stack (by show o + j < 840; omega))
  have hrun := hbf σ ws st.data hl hpre'
  rw [← show st.pc = Kraken.label! newLabel from H.pc] at hrun
  refine (eventually_reaches (s := st) hrun).bind fun st' ⟨h, hre⟩ ↦ ?_
  rcases h with ⟨h1, h2, ⟨-, -, h5, σ', T, N, h6, h7, h8, h9, h10, h11, ⟨w0, w1, w2, w3, w4, w5, w6⟩, -, hN⟩, hk⟩ | h
  swap
  · exact .done _ (.inr (.inl (stop_sub (mem_subs hi (by decide +kernel)) h0 H.pc hre h)))
  rw [hdi] at h6 w0 w1 w2 w3 w4 w5 w6
  rw [hl] at h9 h10 h11 w0 w2 w3 w5 w6 hN
  have inO : ∀ q, InRange (c.l + BitVec.ofNat 64 o) 56 q → InDr c [(0, 16), (o, o + 56)] q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), o + j, by omega, by simp, by simp only; omega, Prove.add_add_ofNat _ _ _⟩
  have hF := frame_of_rel (W := InRange (c.l + BitVec.ofNat 64 o) 56) (G := fun _ ↦ False) h6 (fun _ h ↦ .inl h) (fun _ h ↦ h) (fun q hq ho ↦ ?_) hk
  swap
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    refine (h7 _ ho).elim (hfo.2.2.2.2 j hj).1 fun h ↦ ?_
    have := hfo.1 j hj
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this; cases this
  have hborn : ∀ {p : BitVec 64} {n : Nat}, Handed (newStack Si) σ σ' (fun _ ↦ False) st.data st'.data p n → ∀ q, InRange p n q → Born σ st.data.dmem q := fun hH q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact (hH.2.2 i hi).1.imp_right fun h' ↦ h'.resolve_right id
  have hlv : σ'.live = (N, 49152) :: (T, 198912) :: σ.live := h11
  have hpw := h6.apart.2.1
  unfold LiveDisjoint at hpw
  rw [hlv] at hpw
  obtain ⟨pw1, pw2⟩ := List.pairwise_cons.mp hpw
  obtain ⟨pw2, pw3⟩ := List.pairwise_cons.mp pw2
  have sub : ∀ x ∈ bl, x ∈ σ.live := fun x hx ↦ (H.run.blocks x hx).1
  obtain ⟨a1, a2⟩ := H.run.after (bl' := (N, 49152) :: (T, 198912) :: bl) (D := fun _ ↦ False) (G := fun _ ↦ False) (dr := [(0, 16), (o, o + 56)]) he H.rsp H.df hS hF h2 h5 (List.mem_cons_self ..)
    (fun q hq ↦ hq.imp_right fun hq ↦ .inl (inO q hq)) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun b hb ↦ .inl (by rw [hlv]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
    (fun b hb ↦ by
      rw [hlv] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr fun q hq ↦ .inl (hborn h10 q hq)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr fun q hq ↦ .inl (hborn h9 q hq)
      · exact .inl hb)
    (fun b hb ↦ by
      rw [hlv]
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨List.mem_cons_self .., .inr fun q hq ↦ .inl (hborn h10 q hq)⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), .inr fun q hq ↦ .inl (hborn h9 q hq)⟩
      · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub b hb)), .inl hb⟩)
    (List.pairwise_cons.mpr ⟨fun b hb ↦ pw1 b ((List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self ..) fun hb ↦ List.mem_cons_of_mem _ (sub b hb)), List.pairwise_cons.mpr ⟨fun b hb ↦ pw2 b (sub b hb), H.run.blApart⟩⟩)
  have hsv := Skip.saved_own h6
  have K : Kp c σ [(0, 16), (o, o + 56)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' := ⟨hsv.1, a2⟩
  have w : ∀ {j : Nat} {v : BitVec 64}, UsizeAt st'.data.dmem (c.l + BitVec.ofNat 64 o + BitVec.ofNat 64 j) v.toNat → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + j)) 8 v.toNat := fun h ↦ by
    rw [← Prove.add_add_ofNat]; exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
  refine cont st' σ' T N (H.back he h1 a2 (fun q hq ↦ hq.elim False.elim False.elim) a1) K ?_ (fun e he' h hh i hi ↦ by rw [show 64 * e + 32 * h + i = entryBytes * e + 32 * h + i from rfl]; exact hN e he' h hh i hi)
    (K.bl he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) (h0.trans hre)
  exact .cons (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt w0) (.cons (w w1) (.cons (w w2) (.cons (w w3) (.cons (w w4) (.cons (w w5) (.cons (w w6) .nil))))))

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.bitFold_abort
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.AtCall.bitFold
