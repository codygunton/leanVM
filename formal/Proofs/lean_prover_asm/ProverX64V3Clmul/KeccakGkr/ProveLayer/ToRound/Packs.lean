module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PacksWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MapsHeld
import ProverAsm.Heavy

/-!
# The packs' weights of `RowMaps` in `prove_layer` (x86-64)

- `PackAt j`: the loop over the `16` weights with `j` of them in the power basis; `SizesAt.packs`: from the call of `eq_table` (`3711`) to its head; `PackAt.turn`: a weight;
- `FoldAt`: the call of `calloc` for the images (`3957`), the weights' words in the frame; `SizesAt.fold`: from the call of `eq_table` to it, or a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF foldWords basisAt toPolyWords)
open ProverAsm.Model.KeccakGkr.Clmul (toLimbs)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (eqTable)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round

@[expose] public section

/-- Word `n` of the weights: word `n % 3` of weight `n / 3`. -/
def pkW (x : LayerState) (n : Nat) : Nat := foldWords (basisAt x.s) x.rs (n % 3) (n / 3)

/-- **The loop's head** (`3743`), or its end (`3779`), with `j` weights done: `u` is `eq_table`'s list, `w` the code's. -/
structure PackAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C w u : BitVec 64) (i j : Nat) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((w, 384) :: (u, 384) :: mBl a P B V C) sp pf pv σ i st
  held : MHeld a d m0 P B V C x st.data
  m : FW m0 st.data 800 (2 ^ (packLog a.steps - 4))
  rbx : reg st.data .rbx = u
  ptr : FW m0 st.data 432 w.toNat
  num : FW m0 st.data 240 16 ∧ FW m0 st.data 49856 16
  els : ∀ i < 16, ElemAt st.data.dmem (u + BitVec.ofNat 64 (24 * i)) ((eqTable x.rs).getD i 0)
  out : ∀ n < 3 * j, WordAt st.data.dmem (w + BitVec.ofNat 64 (8 * n)) 8 (pkW x n)

/-- The registers at the loop's head. -/
structure PackRegs (P : Ptrs2) (j : Nat) (m : MachineData) : Prop where
  rsi : reg m .rsi = BitVec.ofNat 64 j
  rax : reg m .rax = P.basis + 16#64
  rcx : reg m .rcx = 24#64
  rdx : reg m .rdx = 147456#64

/-- **At the call of `calloc` for the images** (`3957`): word `t` of weight `q` is at `1984 + 128 t + 8 q`. -/
structure FoldAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C w : BitVec 64) (st : MachineState) : Prop where
  at_ : ∃ σ, AtCall k (a.call rt S m0) lines ((w, 384) :: mBl a P B V C) sp pf pv σ "calloc" 3957 st
  rdi : reg st.data .rdi = 8192#64
  rsi : reg st.data .rsi = 1#64
  held : MHeld a d m0 P B V C x st.data
  m : FW m0 st.data 800 (2 ^ (packLog a.steps - 4))
  ptr : FW m0 st.data 432 w.toNat
  fold : ∀ n < 48, FW m0 st.data (1984 + 8 * n) (foldWords (basisAt x.s) x.rs (n / 16) (n % 16))

end

public section

theorem call3710 : (3710, some ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel) ∈ callsIn ProverX64V3Clmul.KeccakGkr.Rows.layerCode 0 ProverX64V3Clmul.KeccakGkr.Rows.layerCode.length := call_3710

section
variable [Kraken.Labels] {c : LCall} {m : MachineData} {fx : List Fx} {w r : List Region} {ret : BitVec 64}

/-- The bytes of a word of the frame, as a walk's start wants them. -/
theorem fbytes {o v : Nat} (h : FW c.m0 m o v) : ∀ i < 8, m.dmem.get? ((sE m c fx w r ret).base 0 + BitVec.ofNat 64 (o + 16 + i)) = some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 v) i) := fun i hi ↦ by
  have := WordAt.byte h hi
  rw [lf_eq, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  refine this.trans ?_
  rw [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 h), Nat.pow_mul]

end

theorem basis_num [Kraken.Labels] {a : LayerArgs} {d : Nat} {m0 m : MachineData} {P : Ptrs2} {x : LayerState} (H : SkHeld a d m0 P x m) : FW m0 m 1568 24 := by
  have := H.field.field.2.1
  exact u_word (by exact (lf_add m0 1552 16) ▸ this)

/-- An element of a block that stays. -/
theorem elemSame' {d1 d2 : DataMem} {b : Region} {o : Nat} {y : E} (h : Same (InRange b.1 b.2) d1 d2) (ho : o + 24 ≤ b.2) (he : ElemAt d1 (b.1 + BitVec.ofNat 64 o) y) : ElemAt d2 (b.1 + BitVec.ofNat 64 o) y :=
  elemSame h he fun u hu ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_of_lt _ (by omega)

variable [Host] {k : Nat} {rt : Runtime} {S Si Sc : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr}
  {st s0 : MachineState} {M : MachineState → Prop} {B V C : BitVec 64}

/-- **`eq_table` of the skip rounds' challenges, and the list** (`3711` to `3743`). -/
theorem SizesAt.packs (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc) (hSe : Fits (a.call rt S m0) (frameSize + stackFor 4 Sc))
    (h4 : x.rs.length = 4) (hT : packLog a.steps ≤ 51) (H : SizesAt k rt S a d m0 lines P x sp pf pv B V C st) (cont : ∀ st' lines' w u, PackAt k rt S a d m0 lines' P x sp pf pv B V C w u 3743 0 st' → PackRegs P 0 st'.data → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have hb : (P.point, 24 * a.claim.point.length) ∈ mBl a P B V C := by simp [Ptrs2.blocks]
  have hle := H.sk.lenX
  refine Goes.ofL (A := fun s2 ↦ ∃ σ2 l' u, AtL k (a.call rt S m0) l' ((u, 384) :: mBl a P B V C) sp pf pv σ2 3711 s2 ∧ (∀ r, calleeSaved r = true → reg s2.data r = reg st.data r) ∧
      Eff (a.call rt S m0) (mBl a P B V C) [(0, 16), (49872, 49896)] st.data.dmem s2.data.dmem ∧ FW m0 s2.data 49856 16 ∧ FW m0 s2.data 49864 u.toNat ∧ FW m0 s2.data 49872 16 ∧
      ∀ i < 16, ElemAt s2.data.dmem (u + BitVec.ofNat 64 (24 * i)) ((eqTable x.rs).getD i 0)) ?_ ?_
  · refine A.eqTable heq hSc he (.refl _) (i := 3710) call3710 (xs := x.rs) (by rw [h4]; decide) (by rw [h4]; exact hSe) (o := 49872) H.rdi (by decide) (by decide) (a := P.point) H.rsi H.rdx
      (A.run.block_area he A.rsp A.df (by rw [h4]; exact hSe) hb (by show 24 * x.rs.length ≤ 24 * a.claim.point.length; omega)) (.inl ?_) (fun j hj ↦ ?_) fun s2 σ2 l' u A2 K2 w0 w8 w16 hE _ _ _ ↦ ?_
    · refine ProverX64V3Clmul.KeccakGkr.Prove.apart_of_bytes (by decide) (by rw [h4]; decide) fun j hj hin ↦ ?_
      obtain ⟨t, ht, e⟩ := eq_add_of_inRange hin
      rw [Prove.add_add_ofNat] at e
      refine (A.run.block_off he hb (inRange_of_lt P.point (show j < 24 * a.claim.point.length by omega))).1 ?_
      rw [e]
      exact he.stk_ret (he.frameOk.1.frame_stack (o := 49872 + t) (show _ < 74480 by omega))
    · obtain ⟨e0, e1, e2⟩ := H.sk.words3.rs j hj
      dsimp only at e0 e1 e2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at e0 e1 e2
      exact ⟨Round.wordAt_of_kw e0, Round.wordAt_of_kw e1, Round.wordAt_of_kw e2⟩
    rw [h4] at A2 w0 w16 hE
    have E2 : Eff (a.call rt S m0) (mBl a P B V C) [(0, 16), (49872, 49896)] st.data.dmem s2.data.dmem := K2.lst.eff fun b hb q hq ↦ by
      have hsh := (A.run.blOff b hb q hq).1
      exact ⟨A.run.blk_keep he hb hq, fun h ↦ hsh (.inl (.inr (.inr h))), fun h ↦ hsh (.inl (h.resolve_right id))⟩
    refine .done _ (.inl ⟨σ2, l', u, A2, K2.regs, E2, fw_of (c := a.call rt S m0) w0, fw_of (c := a.call rt S m0) w8, fw_of (c := a.call rt S m0) w16, fun j hj ↦ ?_⟩)
    obtain ⟨b0, b1, b2⟩ := hE j hj
    rw [ProverAsm.Mle.eqTable_getD _ (by rw [h4]; exact hj)]
    exact ⟨Round.word_kw b0, Round.word_kw b1, Round.word_kw b2⟩
  rintro s2 ⟨σ2, l', u, A2, sv2, E2, w0, w8, w16, hE⟩
  have H2 : MHeld a d m0 P B V C x s2.data := (⟨H.sk, H.new, H.sizes, H.scratch⟩ : MHeld a d m0 P B V C x st.data).eff E2 (by decide) fun _ h ↦ h
  refine walkO hp he A2 3721 (fx := [.got "malloc"]) [] [] (nw := 0) oaRun (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial
    ⟨fbytes (c := a.call rt S m0) (o := 49872) (v := 16) w16, trivial⟩ trivial fun T hT' s3 W3 b3 E3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT'
  have E3 : Eff (a.call rt S m0) ((u, 384) :: mBl a P B V C) _ s2.data.dmem s3.data.dmem := E3 _ fun _ h ↦ ⟨.inl h, fun _ h ↦ absurd h List.not_mem_nil⟩
  have A3 := W3.call he A2 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have m3 : FW m0 s3.data 800 (2 ^ (packLog a.steps - 4)) := by
    have := W3.fw (o := 816) (v := .reg .r14) (by simp [toOA]) ((sv2 .r14 rfl).trans H.r14)
    rwa [← lf_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at this
  have q3 : FW m0 s3.data 240 16 := by
    have := W3.fw (o := 256) (v := .lit 16) (by simp [toOA]) rfl
    rwa [← lf_eq] at this
  have sub : ∀ b ∈ mBl a P B V C, b ∈ (u, 384) :: mBl a P B V C := fun _ h ↦ List.mem_cons_of_mem _ h
  have rb3 : reg s3.data .rbx = u := (W3.regs (.rbx, fL 49864) (by simp [toOA])).trans (fe (c := a.call rt S m0) w8)
  refine mallocG L.malloc L.fits he A3 (n := 384) (by rw [show reg s3.data .rdi = _ from W3.regs (.rdi, .lit 384) (by simp [toOA])]; rfl) (by decide) (fun s4 N4 ↦ ?_) fun s4 N4 ↦ ?_
  · obtain ⟨σ4, a4⟩ := N4.at_
    refine walkO hp he a4 0 (fx := []) [] [] (nw := 0) obnRun (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) ⟨N4.rax, trivial⟩ trivial trivial trivial trivial fun T hT s5 W5 b5 E5 ↦ ?_
    obtain rfl := List.mem_singleton.mp hT
    exact refuse hp he (i := 10612) ⟨b5, W5.stop⟩ ob0Run call_3720 rfl N4.null a4.pc W5.reach
  obtain ⟨σ4, a4⟩ := N4.at_
  generalize hW : reg s4.data .rax = w at *
  have E4 := N4.eff ((u, 384) :: mBl a P B V C) fun _ h ↦ .inl h
  have H4 := (H2.eff E3 (by decide) sub).eff E4 (by decide) sub
  have f9 := fwSame (E4.fr (R := [(1568, 1576)]) (by decide)) (by decide) (fwSame (E3.fr (R := [(1568, 1576)]) (by decide)) (by decide) (basis_num H2.sk))
  refine walkO hp he a4 0 (fx := []) [] [] (nw := 0) obRun (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial
    ⟨fbytes (c := a.call rt S m0) (o := 1568) (v := 24) f9, trivial⟩ trivial fun T hT s5 W5 b5 E5 ↦ ?_
  have E5 := E5 ((w, 384) :: (u, 384) :: mBl a P B V C) fun _ h ↦ ⟨.inl h, fun _ h ↦ absurd h List.not_mem_nil⟩
  rcases List.mem_cons.mp hT with rfl | hT
  swap
  · obtain rfl := List.mem_singleton.mp hT
    have := W5.conds (raxZ, true) (by simp [toON, toNull])
    rw [raxZ_ev, show (oE _ (a.call rt S m0) _ _ _ _).regs .rax = _ from hW] at this
    exact absurd (eq_of_beq this) (hW ▸ N4.ne)
  have E35 := (E4.mono (W' := (0, 16) :: toOB.fr) (fun _ h ↦ h) (by decide)).trans (E5.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide))
  refine cont s5 l' w u ⟨⟨_, b5, W5.stop⟩, H4.eff E5 (by decide) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), fwSame (E35.fr (R := [(800, 808)]) (by decide)) (by decide) m3, (W5.regs (.rbx, .reg .rbx) (by simp [toOB])).trans ((N4.saved .rbx rfl).trans rb3), ?_,
    ⟨fwSame (E35.fr (R := [(240, 248)]) (by decide)) (by decide) q3, fwSame (E35.fr (R := [(49856, 49864)]) (by decide)) (by decide) (fwSame (E3.fr (R := [(49856, 49864)]) (by decide)) (by decide) w0)⟩, fun i hi ↦ ?_, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩ ⟨?_, ?_, ?_, ?_⟩
  · have := W5.fw (o := 448) (v := .reg .rax) (by simp [toOB]) hW
    rwa [← lf_eq] at this
  · exact elemSame' (b := (u, 384)) (E35.blk (List.mem_cons_self ..)) (show 24 * i + 24 ≤ 384 by omega) (elemSame' (b := (u, 384)) (E3.blk (List.mem_cons_self ..)) (show 24 * i + 24 ≤ 384 by omega) (hE i hi))
  · exact W5.regs (.rsi, .lit 0) (by simp [toOB])
  · refine (W5.regs (.rax, sA (.lit 16) (fL 1560)) (by simp [toOB])).trans ((ev_add _ _).trans ?_)
    rw [fe (c := a.call rt S m0) H4.sk.words3.basis.2, BitVec.add_comm]
    rfl
  · exact W5.regs (.rcx, .lit 24) (by simp [toOB])
  · exact W5.regs (.rdx, .lit 147456) (by simp [toOB])

/-- **A weight** of the loop at `3743`. -/
theorem PackAt.turn (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {w u : BitVec 64} {j : Nat} (H : PackAt k rt S a d m0 lines P x sp pf pv B V C w u 3743 j st) (G : PackRegs P j st.data) (hj : j < 16)
    (cont : ∀ b st', PackAt k rt S a d m0 lines P x sp pf pv B V C w u (if b then 3779 else 3743) (j + 1) st' → b = decide (j + 1 = 16) → (b = false → PackRegs P (j + 1) st'.data) → (b = true → reg st'.data .r15 = 16#64) → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have hbs : (P.basis, 147456) ∈ mBl a P B V C := by simp [Ptrs2.blocks]
  have hne : ∀ {b : Region}, b ∈ (u, 384) :: mBl a P B V C → (w, 384) ≠ b := fun hb ↦ ne_bl A.run (l := []) rfl hb
  have rs24 : ∀ {env : Env}, env.regs .rsi = reg st.data .rsi → (s8 (ToRound.s3 (.reg .rsi))).eval env = BitVec.ofNat 64 (24 * j) := fun h ↦ ev_s83 (x := .reg .rsi) (h.trans G.rsi)
  obtain ⟨e0, e1, e2⟩ := elem_words (H.els j hj)
  have hev : ∀ t < 3, (elW t).eval (oE st.data (a.call rt S m0) [] [⟨(w, 384), 24 * j, 24⟩] [⟨(u, 384), 24 * j, 24⟩, ⟨(P.basis, 147456), 0, 147456⟩] (k + 0)) = toLimbs (toF ((eqTable x.rs).getD j 0)) t := fun t ht ↦ by
    interval_cases t
    · exact ld_eval (i := 2) (b := (u + BitVec.ofNat 64 (24 * j), 24)) rfl e0
    · exact ld_eval (i := 2) (b := (u + BitVec.ofNat 64 (24 * j), 24)) rfl e1
    · exact ld_eval (i := 2) (b := (u + BitVec.ofNat 64 (24 * j), 24)) rfl e2
  refine walkO hp he A 0 (fx := []) [⟨(w, 384), 24 * j, 24⟩] [⟨(u, 384), 24 * j, 24⟩, ⟨(P.basis, 147456), 0, 147456⟩] (nw := 1) ocRun (by decide) rfl
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl (by simp), (show 0 < 24 by decide), by show 24 * j + 24 ≤ 384; omega⟩)
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨.inl (by simp), (show 0 < 24 by decide), by show 24 * j + 24 ≤ 384; omega⟩
      · exact ⟨.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbs)), (show 0 < 147456 by decide), (show 0 + 147456 ≤ 147456 by decide)⟩) (List.pairwise_singleton _ _)
    (fun x hx y hy ↦ by
      obtain rfl := List.mem_singleton.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hne (List.mem_cons_self ..)
      · exact hne (List.mem_cons_of_mem _ hbs))
    ⟨G.rax.trans ?_, G.rcx, G.rdx, trivial⟩ ⟨?_, ?_, trivial⟩ trivial ⟨fbytes (c := a.call rt S m0) (o := 240) (v := 16) H.num.1, trivial⟩ (allOf_of fun q hq ↦ ?_) fun T hT s1 W1 b1 E1 ↦ ?_
  · show _ = (P.basis + BitVec.ofNat 64 0) + BitVec.ofInt 64 16
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · exact al_ok (b := w + BitVec.ofNat 64 (24 * j)) (n := 24) rfl (by rw [ev_add, rs24 rfl, fe (c := a.call rt S m0) H.ptr])
  · exact al_ok (b := u + BitVec.ofNat 64 (24 * j)) (n := 24) rfl (by rw [ev_add, rs24 rfl]; exact congrArg (· + _) H.rbx)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact tpI_lt (x := toF ((eqTable x.rs).getD j 0)) hev (List.mem_range.mp ht)
  have hb : ∃ b, T = toOC b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    exact hT.elim (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩
  obtain ⟨b, rfl⟩ := hb
  have E1a : Eff (a.call rt S m0) ((u, 384) :: mBl a P B V C) ((0, 16) :: (toOC b).fr) st.data.dmem s1.data.dmem := E1 _ fun b hb ↦ ⟨.inl (List.mem_cons_of_mem _ hb), fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact hne hb⟩
  have E1a : Eff (a.call rt S m0) ((u, 384) :: mBl a P B V C) [(0, 16), (11472, 11496)] st.data.dmem s1.data.dmem := E1a
  have hcx1 : (sA (.reg .rsi) (.lit 1)).eval (oE st.data (a.call rt S m0) [] [⟨(w, 384), 24 * j, 24⟩] [⟨(u, 384), 24 * j, 24⟩, ⟨(P.basis, 147456), 0, 147456⟩] (k + 0)) = BitVec.ofNat 64 (j + 1) := by
    rw [ev_add, show (Sym.reg .rsi).eval _ = reg st.data .rsi from rfl, G.rsi, ev_lit, ofNat_add64]
  have hbj : b = decide (j + 1 = 16) := by
    have hcd : (SBool.cmp .eq .W64 (sA (.reg .rsi) (.lit 1)) (.lit 16)).eval _ = b := W1.conds (.cmp .eq .W64 (sA (.reg .rsi) (.lit 1)) (.lit 16), b) (by simp [toOC])
    rw [← hcd, ev_eq, hcx1, ev_lit, Bool.beq_eq_decide_eq]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  refine cont b s1 ⟨⟨_, b1, W1.stop⟩, H.held.eff E1a (by decide) fun _ h ↦ List.mem_cons_of_mem _ h, fwSame (E1a.fr (R := [(800, 808)]) (by decide)) (by decide) H.m, (W1.regs (.rbx, .reg .rbx) (by simp [toOC])).trans H.rbx,
    fwSame (E1a.fr (R := [(432, 440)]) (by decide)) (by decide) H.ptr, ⟨fwSame (E1a.fr (R := [(240, 248)]) (by decide)) (by decide) H.num.1, fwSame (E1a.fr (R := [(49856, 49864)]) (by decide)) (by decide) H.num.2⟩,
    fun i hi ↦ elemSame' (b := (u, 384)) (E1a.blk (List.mem_cons_self ..)) (show 24 * i + 24 ≤ 384 by omega) (H.els i hi), fun n hn ↦ ?_⟩ hbj (fun hbf ↦ ⟨(W1.regs (.rsi, sA (.reg .rsi) (.lit 1)) (by simp [toOC])).trans hcx1, ?_, W1.regs (.rcx, .lit 24) (by simp [toOC]),
      W1.regs (.rdx, .lit 147456) (by simp [toOC])⟩) fun _ ↦ W1.regs (.r15, .lit 16) (by simp [toOC])
  · by_cases h : n < 3 * j
    · exact part_word he A.run (x := ⟨(w, 384), 24 * j, 24⟩) W1 (fun y hy ↦ by simp [toOC] at hy; rw [hy]; rfl) (.inl (List.mem_cons_self ..)) (show 24 * j + 24 ≤ 384 by omega) (show 8 * n + 8 ≤ 384 by omega) (.inl (show 8 * n + 8 ≤ 24 * j by omega)) (H.out n h)
    obtain ⟨t, rfl⟩ : ∃ t, n = 3 * j + t := ⟨n - 3 * j, by omega⟩
    have ht : t < 3 := by omega
    have tv := tpS_val (r := 3) (tb := basisAt x.s) hev (fun i hi b hb t ht ↦ by
      have hf := H.held.sk.field.field.2.2.2.2.1.2 (768 * i + 3 * b + t) (by omega)
      simp only [show (768 * i + 3 * b + t) / 768 = i by omega, show (768 * i + 3 * b + t) % 768 / 3 = b by omega, show (768 * i + 3 * b + t) % 3 = t by omega, show 8 * (768 * i + 3 * b + t) = 6144 * i + 24 * b + 8 * t by omega] at hf
      exact ld_eval (i := 3) (b := (P.basis + BitVec.ofNat 64 0, 147456)) rfl (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hf)) t ht
    have hkc : pkW x (3 * j + t) = (ProverAsm.Model.KeccakGkr.Clmul.PowerBasis.toPoly (basisAt x.s) (toF ((eqTable x.rs).getD j 0)) t).toNat := by
      unfold pkW
      rw [show (3 * j + t) % 3 = t by omega, show (3 * j + t) / 3 = j by omega]
      rfl
    have hb1 : (oE st.data (a.call rt S m0) [] [⟨(w, 384), 24 * j, 24⟩] [⟨(u, 384), 24 * j, 24⟩, ⟨(P.basis, 147456), 0, 147456⟩] (k + 0)).base 1 = w + BitVec.ofNat 64 (24 * j) := rfl
    rw [hkc, ← tv, show 8 * (3 * j + t) = 24 * j + 8 * t by omega, BitVec.ofNat_add, ← BitVec.add_assoc, ← hb1]
    interval_cases t
    · exact W1.words (1, 0, tpS elW 3 0 24) (List.mem_cons_self ..)
    · exact W1.words (1, 8, tpS elW 3 1 24) (by unfold toOC; simp only [List.mem_cons, true_or, or_true])
    · exact W1.words (1, 16, tpS elW 3 2 24) (by unfold toOC; simp only [List.mem_cons, true_or, or_true])
  · refine (W1.regs (.rax, .ptr 3 16) (by simp [toOC])).trans ?_
    show (P.basis + BitVec.ofNat 64 0) + BitVec.ofInt 64 16 = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl

/-- **All weights.** -/
theorem PackAt.loop (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {w u : BitVec 64} (cont : ∀ st', PackAt k rt S a d m0 lines P x sp pf pv B V C w u 3779 16 st' → reg st'.data .r15 = 16#64 → Goes k s0 M st') :
    ∀ {n j : Nat} {st : MachineState}, j + n = 16 → 0 < n → PackAt k rt S a d m0 lines P x sp pf pv B V C w u 3743 j st → PackRegs P j st.data → Goes k s0 M st := by
  intro n
  induction n with
  | zero => exact fun _ h ↦ absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro j st hjn _ H G
    refine H.turn hp he G (by omega) fun b st' H' hb hG h15 ↦ ?_
    cases b with
    | true =>
      have e : j + 1 = 16 := of_decide_eq_true hb.symm
      rw [e] at H'
      exact cont st' H' (h15 rfl)
    | false => exact ih (by omega) (by have := of_decide_eq_false hb.symm; omega) H' (hG rfl)

/-- **From the call of `eq_table` to the call of `calloc` for the images** (`3711` to `3957`). -/
theorem SizesAt.fold (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc) (hSe : Fits (a.call rt S m0) (frameSize + stackFor 4 Sc))
    (h4 : x.rs.length = 4) (hT : packLog a.steps ≤ 51) (H : SizesAt k rt S a d m0 lines P x sp pf pv B V C st) (cont : ∀ st' lines' w, FoldAt k rt S a d m0 lines' P x sp pf pv B V C w st' → Goes k s0 M st') : Goes k s0 M st := by
  refine H.packs hp he L heq hSc hSe h4 hT fun s1 l' w u H1 G1 ↦ H1.loop hp he (fun s2 H2 h15 ↦ ?_) (n := 16) (by decide) (by decide) G1
  obtain ⟨σ, A⟩ := H2.at_
  refine walkO hp he A 3784 (fx := [.got "free"]) [] [] (nw := 0) odRun (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial
    ⟨fbytes (c := a.call rt S m0) (o := 49856) (v := 16) H2.num.2, trivial⟩ trivial fun T hT' s3 W3 b3 E3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT'
  have A3 := W3.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E3 : Eff (a.call rt S m0) ((w, 384) :: mBl a P B V C) [(0, 16)] s2.data.dmem s3.data.dmem := E3 _ fun _ h ↦ ⟨.inl ((List.mem_cons.mp h).elim (fun h ↦ h ▸ List.mem_cons_self ..) fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)), fun _ h ↦ absurd h List.not_mem_nil⟩
  refine freeG L.free L.fits he A3 (b := (u, 384)) (bl' := (w, 384) :: mBl a P B V C) ((W3.regs (.rdi, .reg .rbx) (by simp [toOD])).trans H2.rbx) (by simp) (.cons_cons _ (.cons _ (.refl _))) (fun hb ↦ ?_) fun s4 σ4 A4 sv4 E4 ↦ ?_
  · have hn := run_nodup A.run
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    exact (List.mem_cons.mp hb).elim (fun h ↦ hn.1.1 h.symm) hn.2.1
  have E4 : Eff (a.call rt S m0) ((w, 384) :: mBl a P B V C) [(0, 16)] s3.data.dmem s4.data.dmem := E4 _ fun _ h ↦ .inl h
  have E34 := E3.trans E4
  have H4 := H2.held.eff E34 (by decide) fun _ h ↦ List.mem_cons_of_mem _ h
  have p4 : FW m0 s4.data 432 w.toNat := fwSame (E34.fr (R := [(432, 440)]) (by decide)) (by decide) H2.ptr
  have hf : ∀ n < 48, WordAt s4.data.dmem (w + BitVec.ofNat 64 (8 * n)) 8 (pkW x n) := fun n hn ↦ E34.word (b := (w, 384)) (List.mem_cons_self ..) (show 8 * n + 8 ≤ 384 by omega) (H2.out n hn)
  refine walkO hp he A4 3957 (fx := [.got "calloc"]) [] [⟨(w, 384), 0, 384⟩] (nw := 0) oeRun (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil)
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl (List.mem_cons_self ..), (show 0 < 384 by decide), (show 0 + 384 ≤ 384 by decide)⟩) .nil (fun _ h ↦ absurd h List.not_mem_nil)
    ⟨(sv4 .r15 rfl).trans ((W3.regs (.r15, .reg .r15) (by simp [toOD])).trans h15), trivial⟩ ⟨al_ok (b := w + BitVec.ofNat 64 0) (n := 384) rfl ((fe (c := a.call rt S m0) p4).trans (BitVec.add_zero _).symm), trivial⟩ trivial trivial trivial
    fun T hT' s5 W5 b5 E5 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT'
  have E5 : Eff (a.call rt S m0) ((w, 384) :: mBl a P B V C) ((0, 16) :: toOE.fr) s4.data.dmem s5.data.dmem := E5 _ fun _ h ↦ ⟨.inl h, fun _ h ↦ absurd h List.not_mem_nil⟩
  refine cont s5 l' w ⟨⟨_, W5.call he A4 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl⟩, W5.regs (.rdi, .lit 8192) (by simp [toOE]), W5.regs (.rsi, .lit 1) (by simp [toOE]), H4.eff E5 (by decide) fun _ h ↦ List.mem_cons_of_mem _ h,
    fwSame (E5.fr (R := [(800, 808)]) (by decide)) (by decide) (fwSame (E34.fr (R := [(800, 808)]) (by decide)) (by decide) H2.m), fwSame (E5.fr (R := [(432, 440)]) (by decide)) (by decide) p4, fun n hn ↦ ?_⟩
  have hw := hf (3 * (n % 16) + n / 16) (by omega)
  have e1 : pkW x (3 * (n % 16) + n / 16) = foldWords (basisAt x.s) x.rs (n / 16) (n % 16) := by unfold pkW; congr 1 <;> omega
  rw [e1, show 8 * (3 * (n % 16) + n / 16) = 24 * (n % 16) + 8 * (n / 16) by omega] at hw
  have hlt : foldWords (basisAt x.s) x.rs (n / 16) (n % 16) < 2 ^ 64 := BitVec.isLt _
  have := W5.fw (o := 2000 + 8 * n) (v := .load 2 (24 * (n % 16) + 8 * (n / 16)) 8) (List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩)
    (ProverX64V3Clmul.Trace.eval_load (r := 2) (off := 24 * (n % 16) + 8 * (n / 16)) (v := foldWords (basisAt x.s) x.rs (n / 16) (n % 16)) (by
      rw [Env.base_eq (b := w + BitVec.ofNat 64 0) (n := 384) rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  show WordAt s5.data.dmem (lf m0 (1984 + 8 * n)) 8 _
  rw [show lf m0 (1984 + 8 * n) = (a.call rt S m0).l + BitVec.ofNat 64 (1984 + 8 * n + 16) from lf_eq (a.call rt S m0) _, show 1984 + 8 * n + 16 = 2000 + 8 * n by omega]
  exact this

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.SizesAt.fold
