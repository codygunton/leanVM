module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.SkHeld
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Alloc
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Lookup
import ProverAsm.Heavy

/-!
# `Round::new` in `prove_layer`: the weights' row and the constants (x86-64)

- `NewAt j`: the loop's head with `j` positions done. The block `W` has their weights' words in the power basis, the block `C` their constants' words;
- `new_start`: from `SkipCut` (`3418`) to `NewAt 0`, or a refused allocation;
- `NewAt.turn`: a position.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF toE_toF fieldOf basisAt toPolyWords weightPolys)
open ProverAsm.Model.KeccakGkr.Clmul (toLimbs)
open ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks vecBlock claimBlocks)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round
open ProverAsm.Whir.X64.FoldRows (xo)

@[expose] public section

/-- Word `t` of weight `i` in the power basis. -/
def wCol (a : LayerArgs) (s : E) (i t : Nat) : Nat := ((weightPolys (basisAt s) a.claim).getD i (fun _ ↦ 0) t).toNat

/-- Word `t` of the constant `i`. -/
def kCol (a : LayerArgs) (s : E) (i t : Nat) : Nat := toPolyWords (basisAt s) ((roundData a s).constant i) t

/-- **The loop's head** (`3470`) with `j` positions done. -/
structure NewAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (W C : BitVec 64) (i j : Nat) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length) sp pf pv σ i st
  rbx : reg st.data .rbx = W
  r15 : reg st.data .r15 = C
  sk : SkHeld a d m0 P x st.data
  early : Early m0 st.data
  sums : FW m0 st.data 832 P.sums.toNat
  kappa : KarAt st.data.dmem (lf m0 1648) (lf m0 1840) (lf m0 1664) (kappaOf x.s) ∧ FW m0 st.data 1000 (toF (kappaOf x.s)).c2.toNat
  s : ElemAt st.data.dmem (lf m0 49856) x.s
  row : ColsAt st.data.dmem W 3 (wCol a x.s) j
  con : ColsAt st.data.dmem C 3 (kCol a x.s) j

/-- The registers at the loop's head. -/
structure NewRegs (P : Ptrs2) (s : E) (j : Nat) (m : MachineData) : Prop where
  rcx : reg m .rcx = BitVec.ofNat 64 j
  r13 : reg m .r13 = 1600#64
  r8 : reg m .r8 = P.basis + 16#64
  r9 : reg m .r9 = 24#64
  r10 : reg m .r10 = 147456#64
  mm6 : lane64 (m.zmms.get512 .mm6) 0 = BitVec.ofNat 64 gSpillLo ∧ lane64 (m.zmms.get512 .mm6) 1 = BitVec.ofNat 64 gSpillHi
  mm7 : lane64 (m.zmms.get512 .mm7) 0 = (toF (kappaOf s)).c0 ^^^ (toF (kappaOf s)).c2 ∧ lane64 (m.zmms.get512 .mm7) 1 = (toF (kappaOf s)).c1 ^^^ (toF (kappaOf s)).c2

/-- The frame that the loop keeps. -/
abbrev nlR : List (Nat × Nat) := skR ++ earlyR ++ [(832, 840), (1648, 1680), (1840, 1856), (1000, 1008), (49856, 49880)]

end

public section

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData}

/-- A block of the run is no object of the caller's. -/
theorem ne_rs (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) {b b' : Region} (hb : b ∈ bl) (hb' : b' ∈ c.rs) : b ≠ b' := fun e ↦ by
  have h0 := (R.blocks b hb).2.1
  have hq : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := inRange_of_lt _ h0
  exact (R.block_off he hb hq).2.2 ⟨b', hb', e ▸ hq⟩

/-- Two blocks of the run at different places of its list. -/
theorem ne_bl (R : LRun c lines bl sp pf pv σ m) {b b' : Region} {l l' : List Region} (hl : bl = l ++ b :: l') (hb' : b' ∈ l') : b ≠ b' := by
  have h := run_nodup R
  rw [hl, List.nodup_append] at h
  exact fun e ↦ (List.nodup_cons.mp h.2.1).1 (e ▸ hb')

end

theorem u_word {d : DataMem} {p : BitVec 64} {v : Nat} (h : UsizeAt d p v) : WordAt d p 8 v := by
  obtain ⟨hv, hb⟩ := h
  rw [show v.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 v) from rfl, NativeRustcX64.Hasher.wordBytes_ofBitVec] at hb
  have : KeccakF.WordAt d p (BitVec.ofNat 64 v) := fun i hi ↦ by
    have hi : i < 8 := by simpa using hi
    have := hb i (by simpa using hi)
    rw [List.getElem_map, List.getElem_range] at this
    exact this.trans (by simp)
  have := wordAt_of_kw this
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this

theorem ofNat_add64 (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := (BitVec.ofNat_add ..).symm

theorem ofNat_mul64 (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := (BitVec.ofNat_mul ..).symm

section
variable [Kraken.Labels] {env : Env}

theorem ev_add (x y : Sym) : (Sym.bin .add .W64 x y).eval env = x.eval env + y.eval env := ProverAsm.Whir.X64.FoldRows.add64 _ _
theorem ev_mul (x y : Sym) : (Sym.bin .mul .W64 x y).eval env = x.eval env * y.eval env := ProverAsm.Whir.X64.FoldRows.mul64 _ _
theorem ev_xor (x y : Sym) : (Sym.bin .xor .W64 x y).eval env = x.eval env ^^^ y.eval env := ProverAsm.Whir.X64.FoldRows.xor64 _ _
theorem ev_lit (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl

theorem raxZ_ev : raxZ.eval env = (env.regs .rax == 0#64) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.regs .rax) (env.regs .rax)) (BitVec.ofNat 64 0) = _
  rw [ProverAsm.Whir.X64.FoldRows.and64, ProverAsm.Whir.X64.FoldRows.eq64]

theorem al_ok {s : Sym} {i n : Nat} {b : BitVec 64} (hi : env.regions[i]? = some (b, n)) (h : s.eval env = b) : s.eval env = env.base i + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hi, h]
  exact (BitVec.add_zero _).symm

theorem ev_s8 {x : Sym} {n : Nat} (h : x.eval env = BitVec.ofNat 64 n) : (s8 x).eval env = BitVec.ofNat 64 (8 * n) := by rw [ev_mul, h, ev_lit, ofNat_mul64, Nat.mul_comm]
theorem ev_eq (x y : Sym) : (SBool.cmp .eq .W64 x y).eval env = (x.eval env == y.eval env) := ProverAsm.Whir.X64.FoldRows.eq64 _ _
theorem ev_ult (x y : Sym) : (SBool.cmp .ult .W64 x y).eval env = decide ((x.eval env).toNat < (y.eval env).toNat) := ProverAsm.Whir.X64.FoldRows.ult64 _ _

theorem ev_s3 {x : Sym} {n : Nat} (h : x.eval env = BitVec.ofNat 64 n) : (s3 x).eval env = BitVec.ofNat 64 (3 * n) := by rw [ev_add, ev_mul, h, ev_lit, ofNat_mul64, ofNat_add64]; congr 1; omega

theorem ev_s83 {x : Sym} {n : Nat} (h : x.eval env = BitVec.ofNat 64 n) : (s8 (ToRound.s3 x)).eval env = BitVec.ofNat 64 (24 * n) := by rw [ev_s8 (ev_s3 h)]; congr 1; omega

end

section
variable [Kraken.Labels] {c : LCall} {m : MachineData} {fx : List Fx} {w r : List Region} {ret : BitVec 64}

/-- A word of the frame at a walk's start. -/
theorem fe {o : Nat} {v : BitVec 64} (h : FW c.m0 m o v.toNat) : (fL o).eval (sE m c fx w r ret) = v := fl_eval64 h

/-- The constant of a position, in the frame after its walk. -/
theorem kcon_at {Sf : SState} {m' : MachineData} {κ u v : E} {b4 b5 : Region} (h : splIs Sf (karL 0 1648 1840 1664 ++ regL 1 4 ++ regL 2 5) [.m [0] [1, 2]] 11456 11472 = true)
    (hk : KarAt m.dmem (lf c.m0 1648) (lf c.m0 1840) (lf c.m0 1664) κ) (i4 : (sE m c fx w r ret).regions[4]? = some b4) (i5 : (sE m c fx w r ret).regions[5]? = some b5) (hu : ElemAt m.dmem b4.1 u)
    (hv : ElemAt m.dmem b5.1 v) (hm : Match (sE m c fx w r ret) Sf m') : SplitAt m'.dmem (lf c.m0 11456) (lf c.m0 11472) (κ * (u + v)) := by
  let el : Nat → ProverAsm.FieldE.F192 := fun n ↦ toF ([κ, u, v].getD n 0)
  exact splIs_got (el := el) h (by decide) (by decide) (((karL_at rfl hk).append (regL_at i4 rfl hu)).append (regL_at i5 rfl hv)) hm (by
    have z : (⟨0, 0, 0⟩ : ProverAsm.FieldE.F192).toE = 0 := ProverX64V3Clmul.KeccakGkr.ProveLayer.toE_zero
    simp only [valE, It.val, RowsSums.sumE, List.foldr_cons, List.foldr_nil, toE_add, toE_mul, z, add_zero, el, toE_toF, List.getD_cons_zero, List.getD_cons_succ])

theorem fe' {o v : Nat} (h : FW c.m0 m o v) : (fL o).eval (sE m c fx w r ret) = BitVec.ofNat 64 v := fl_eval h

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Si : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState}
  {st s0 : MachineState} {M : MachineState → Prop}

/-- **The weights' row and the constants allocated** (`3418` to `3470`). -/
theorem new_start (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) (hpc : st.pc = Host.addrOf (k + 3418)) (H : SkipCut rt S a d m0 lines P x sp pf pv σc st.data)
    (hlen : x.rs.length ≤ a.claim.point.length) (cont : ∀ st' W C, NewAt k rt S a d m0 lines P x sp pf pv W C 3470 0 st' → NewRegs P x.s 0 st'.data → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨sk, ea⟩ := SkHeld.of H hlen
  have h0 : AtL k (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σc 3418 st := ⟨⟨H.body.rsp.trans (lf_eq (a.call rt S m0) 0), H.body.rbp, H.body.df, H.body.saved, H.body.run⟩, hpc⟩
  have hkap := H.kappa
  refine walk0 hp he h0 3428 (fx := [.got "calloc"]) naRun (by decide) fun T hT s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have h1 := W1.call he h0 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E1 := E1 (P.blocks a.claim.point.length) fun _ h ↦ .inl h
  have q1 : reg s1.data .r13 = 1600#64 := (W1.regs (.r13, .reg .r13) (by simp [toNA])).trans H.r13
  have q2 : reg s1.data .r14 = P.sums := (W1.regs (.r14, .reg .r14) (by simp [toNA])).trans H.r14
  have es : ElemAt s1.data.dmem (lf m0 49856) x.s := by
    obtain ⟨e0, e1, e2⟩ := H.words3.s
    rw [lf8] at e1
    refine elem_of_split ⟨?_, ?_, ?_⟩
    · have := W1.fw (o := 49872) (v := fL 1416) (by simp [toNA]) (fl_eval64 (c := a.call rt S m0) e0)
      rwa [← lf_eq] at this
    · have := W1.fw (o := 49880) (v := fL 1424) (by simp [toNA]) (fl_eval64 (c := a.call rt S m0) e1)
      rw [lf8]
      rwa [← lf_eq] at this
    · have := W1.fw (o := 49888) (v := fL 992) (by simp [toNA]) (fl_eval64 (c := a.call rt S m0) e2)
      rwa [← lf_eq] at this
  have sk1 := sk.eff E1 (by decide) fun _ h ↦ h
  have ea1 := ea.eff E1 (by decide)
  have kp1 := hkap.congr (E1.fr (R := [(1648, 1664), (1000, 1008)]) (by decide)) (by decide) (by decide) (by decide)
  refine callocG L.calloc L.fits he h1 (n := 38400) (by rw [show reg s1.data .rdi = _ from W1.regs (.rdi, .lit 38400) (by simp [toNA]), show reg s1.data .rsi = _ from W1.regs (.rsi, .lit 1) (by simp [toNA])]; exact (by decide : (BitVec.ofNat 64 38400).toNat * (BitVec.ofNat 64 1).toNat = 38400)) (by decide)
    (fun s2 N2 ↦ ?_) fun s2 N2 _ ↦ ?_
  · obtain ⟨σ2, a2⟩ := N2.at_
    refine walk0 hp he a2 3435 (fx := [.got "calloc"]) nbRun (by decide) fun T hT s3 W3 b3 E3 ↦ ?_
    rcases List.mem_cons.mp hT with rfl | hT
    · have := W3.conds (raxZ, false) (by simp [toNB])
      rw [raxZ_ev, show (oE _ (a.call rt S m0) _ _ _ _).regs .rax = _ from N2.rax] at this
      cases this
    · obtain rfl := List.mem_singleton.mp hT
      exact refuse hp he (i := 10568) ⟨b3, W3.stop⟩ nb0Run call_3427 rfl N2.null a2.pc W3.reach
  obtain ⟨σ2, a2⟩ := N2.at_
  generalize hW : reg s2.data .rax = W at *
  have E2 := N2.eff (P.blocks a.claim.point.length) fun _ h ↦ .inl h
  refine walk0 hp he a2 3435 (fx := [.got "calloc"]) nbRun (by decide) fun T hT s3 W3 b3 E3 ↦ ?_
  have E3 := E3 ((W, 38400) :: P.blocks a.claim.point.length) fun _ h ↦ .inl h
  rcases List.mem_cons.mp hT with rfl | hT
  swap
  · obtain rfl := List.mem_singleton.mp hT
    have := W3.conds (raxZ, true) (by simp [toNull])
    rw [raxZ_ev, show (oE _ (a.call rt S m0) _ _ _ _).regs .rax = _ from hW] at this
    exact absurd (eq_of_beq this) (hW ▸ N2.ne)
  have h3 := W3.call he a2 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have r1 : reg s3.data .rbx = W := (W3.regs (.rbx, .reg .rax) (by simp [toNB])).trans hW
  have r2 : reg s3.data .r13 = 1600#64 := (W3.regs (.r13, .reg .r13) (by simp [toNB])).trans ((N2.saved .r13 rfl).trans q1)
  have su : FW m0 s3.data 832 P.sums.toNat := by
    have := W3.fw (o := 848) (v := .reg .r14) (by simp [toNB]) ((N2.saved .r14 rfl).trans q2)
    rwa [← lf_eq] at this
  have sk3 := (sk1.eff E2 (by decide) fun _ h ↦ h).eff E3 (by decide) fun _ h ↦ List.mem_cons_of_mem _ h
  have ea3 := (ea1.eff E2 (by decide)).eff E3 (by decide)
  have kp3 := (kp1.congr (E2.fr (R := [(1648, 1664), (1000, 1008)]) (by decide)) (by decide) (by decide) (by decide)).congr (E3.fr (R := [(1648, 1664), (1000, 1008)]) (by decide)) (by decide) (by decide) (by decide)
  have es3 := (es.congr (E2.fr (R := [(49856, 49880)]) (by decide)) (by decide)).congr (E3.fr (R := [(49856, 49880)]) (by decide)) (by decide)
  refine callocG L.calloc L.fits he h3 (n := 38400) (by rw [show reg s3.data .rdi = _ from W3.regs (.rdi, .lit 38400) (by simp [toNB]), show reg s3.data .rsi = _ from W3.regs (.rsi, .lit 1) (by simp [toNB])]; exact (by decide : (BitVec.ofNat 64 38400).toNat * (BitVec.ofNat 64 1).toNat = 38400)) (by decide)
    (fun s4 N4 ↦ ?_) fun s4 N4 _ ↦ ?_
  · obtain ⟨σ4, a4⟩ := N4.at_
    refine walk0 hp he a4 0 (fx := [.red]) ncRun (by decide) fun T hT s5 W5 b5 E5 ↦ ?_
    rcases List.mem_cons.mp hT with rfl | hT
    · have := W5.conds (raxZ, false) (by simp [toNC])
      rw [raxZ_ev, show (oE _ (a.call rt S m0) _ _ _ _).regs .rax = _ from N4.rax] at this
      cases this
    · obtain rfl := List.mem_singleton.mp hT
      exact refuse hp he (i := 10574) ⟨b5, W5.stop⟩ nc0Run call_3434 rfl N4.null a4.pc W5.reach
  obtain ⟨σ4, a4⟩ := N4.at_
  generalize hC : reg s4.data .rax = C at *
  have E4 := N4.eff ((W, 38400) :: P.blocks a.claim.point.length) fun _ h ↦ .inl h
  refine walk0 hp he a4 0 (fx := [.red]) ncRun (by decide) fun T hT s5 W5 b5 E5 ↦ ?_
  have E5 := E5 ((C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length) fun _ h ↦ .inl h
  rcases List.mem_cons.mp hT with rfl | hT
  swap
  · obtain rfl := List.mem_singleton.mp hT
    have := W5.conds (raxZ, true) (by simp [toNull])
    rw [raxZ_ev, show (oE _ (a.call rt S m0) _ _ _ _).regs .rax = _ from hC] at this
    exact absurd (eq_of_beq this) (hC ▸ N4.ne)
  have sk4 := sk3.eff E4 (by decide) fun _ h ↦ List.mem_cons_of_mem _ h
  have kp4 := kp3.congr (E4.fr (R := [(1648, 1664), (1000, 1008)]) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨k0, k1, k2⟩ := kp4
  rw [lf8] at k1
  have v0 := fe (c := a.call rt S m0) (fx := [.red]) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) k0
  have v1 := fe (c := a.call rt S m0) (fx := [.red]) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) k1
  have v2 := fe (c := a.call rt S m0) (fx := [.red]) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) k2
  have fb := fe (c := a.call rt S m0) (fx := [.red]) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) sk4.words3.basis.2
  have f9 := by
    have := sk4.field.field.2.1
    exact fe' (m := s4.data) (c := a.call rt S m0) (fx := [.red]) (w := []) (r := []) (ret := (Host.addrOf (k + 0)).toBitVec) (o := 1568) (v := 24) (u_word (by exact (lf_add m0 1552 16) ▸ this))
  have wd : ∀ {o : Nat} {v : Sym}, (0, o + 16, v) ∈ toNC.words → ∀ {y : BitVec 64}, v.eval (oE s4.data (a.call rt S m0) [.red] [] [] (k + 0)) = y → FW m0 s5.data o y.toNat := fun h _ e ↦ by
    have := W5.fw h e
    rwa [← lf_eq] at this
  refine cont s5 W C ⟨⟨_, b5, W5.stop⟩, ?_, (W5.regs (.r15, .reg .rax) (by simp [toNC])).trans hC, sk4.eff E5 (by decide) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), (ea3.eff E4 (by decide)).eff E5 (by decide),
    fwSame (E5.fr (R := [(832, 840)]) (by decide)) (by decide) (fwSame (E4.fr (R := [(832, 840)]) (by decide)) (by decide) su), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩,
    (es3.congr (E4.fr (R := [(49856, 49880)]) (by decide)) (by decide)).congr (E5.fr (R := [(49856, 49880)]) (by decide)) (by decide), .zero, .zero⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (W5.regs (.rbx, .reg .rbx) (by simp [toNC])).trans ((N4.saved .rbx rfl).trans r1)
  · exact fwSame (E5.fr (R := [(1648, 1664), (1000, 1008)]) (by decide)) (by decide) k0
  · rw [lf8]; exact fwSame (E5.fr (R := [(1648, 1664), (1000, 1008)]) (by decide)) (by decide) k1
  · exact wd (v := fL 1000) (by simp [toNC]) v2
  · rw [lf8]
    refine wd (v := xo (fL 1656) (fL 1648)) (by simp [toNC]) ?_
    rw [xo, ev_xor, BitVec.xor_comm]
    exact congrArg₂ (· ^^^ ·) v0 v1
  · refine wd (v := xo (fL 1000) (fL 1648)) (by simp [toNC]) ?_
    rw [xo, ev_xor, BitVec.xor_comm]
    exact congrArg₂ (· ^^^ ·) v0 v2
  · rw [lf8]
    refine wd (v := xo (fL 1000) (fL 1656)) (by simp [toNC]) ?_
    rw [xo, ev_xor, BitVec.xor_comm]
    exact congrArg₂ (· ^^^ ·) v1 v2
  · exact fwSame (E5.fr (R := [(1648, 1664), (1000, 1008)]) (by decide)) (by decide) k2
  · exact W5.regs (.rcx, .lit 0) (by simp [toNC])
  · exact (W5.regs (.r13, .reg .r13) (by simp [toNC])).trans ((N4.saved .r13 rfl).trans r2)
  · refine (W5.regs (.r8, sA (.lit 16) (fL 1560)) (by simp [toNC])).trans ((ev_add _ _).trans ?_)
    rw [BitVec.add_comm]
    exact congrArg (· + 16#64) fb
  · exact (W5.regs (.r9, fL 1568) (by simp [toNC])).trans f9
  · refine (W5.regs (.r10, ToRound.s3 (.bin .shl .W64 (fL 1568) (.lit 11))) (by simp [toNC])).trans ?_
    have e : (Sym.bin .shl .W64 (fL 1568) (.lit 11)).eval (oE s4.data (a.call rt S m0) [.red] [] [] (k + 0)) = BitVec.ofNat 64 49152 := by
      show BinOp.apply .shl .W64 ((fL 1568).eval _) (BitVec.ofNat 64 11) = _
      rw [show (fL 1568).eval (oE s4.data (a.call rt S m0) [.red] [] [] (k + 0)) = 24#64 from f9]
      decide
    exact ev_s3 e
  · obtain ⟨S', hm, hmore⟩ := W5.raw
    simp only [toNC, Bool.and_eq_true] at hmore
    obtain ⟨⟨⟨l0, l1⟩, -⟩, -⟩ := hmore
    obtain ⟨_, p0, e0⟩ := laneIs_get l0 (by decide) hm
    obtain ⟨_, p1, e1⟩ := laneIs_get l1 (by decide) hm
    rw [of_decide_eq_true p0] at e0
    rw [of_decide_eq_true p1] at e1
    exact ⟨e0, e1⟩
  · obtain ⟨S', hm, hmore⟩ := W5.raw
    simp only [toNC, Bool.and_eq_true] at hmore
    obtain ⟨⟨-, l0⟩, l1⟩ := hmore
    obtain ⟨_, p0, e0⟩ := laneIs_get l0 (by decide) hm
    obtain ⟨_, p1, e1⟩ := laneIs_get l1 (by decide) hm
    rw [of_decide_eq_true p0, xo, ev_xor, BitVec.xor_comm] at e0
    rw [of_decide_eq_true p1, xo, ev_xor, BitVec.xor_comm] at e1
    exact ⟨e0.trans (congrArg₂ (· ^^^ ·) v0 v2), e1.trans (congrArg₂ (· ^^^ ·) v1 v2)⟩

theorem vecOk_ln {env : Env} {m : MachineData} {r : RegMm} {l : List Sym} (hr : ∀ j < 8, (Sym.vreg r j).eval env = lane64 (m.zmms.get512 r) j) (h : ∀ j (hj : j < l.length), lane64 (m.zmms.get512 r) j = l[j].eval env) :
    VecOk env (lnR r l).2 (m.zmms.get512 (lnR r l).1) := fun j hj ↦ by
  have hj : 64 * j < 512 := hj
  show _ = ((l ++ _).getD j (.lit 0)).eval env
  rw [List.getD_eq_getElem?_getD]
  by_cases h1 : j < l.length
  · rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
    exact h j h1
  · rw [List.getElem?_append_right (by omega), List.getElem?_map, List.getElem?_range (by omega)]
    show _ = (Sym.vreg r (j - l.length + l.length)).eval env
    rw [Nat.sub_add_cancel (by omega), hr j (by omega)]
    rfl


/-- **A position** of the loop at `3470`. -/
theorem NewAt.turn (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (hw : a.claim.weights.length = 1600) {W C : BitVec 64} {j : Nat} (H : NewAt k rt S a d m0 lines P x sp pf pv W C 3470 j st)
    (G : NewRegs P x.s j st.data) (hj : j < 1600)
    (cont : ∀ b st', NewAt k rt S a d m0 lines P x sp pf pv W C (if b then 3583 else 3470) (j + 1) st' → b = decide (j + 1 = 1600) → (b = false → NewRegs P x.s (j + 1) st'.data) → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have hbl : ∀ {b : Region}, b ∈ [(P.basis, 147456), (P.toField, 147456), (P.polys, 38400)] → b ∈ P.blocks a.claim.point.length := fun hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [Ptrs2.blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have ww := fun {i : Nat} (hi : i < 1600) ↦ LRun.weightAt he A.run (i := i) (hi.trans_eq hw.symm)
  have hle : 24 * 1600 ≤ 24 * a.wb.2 := by
    have := (ww hj).2.2
    rwa [show (a.call rt S m0).cl.weights.length = 1600 from hw] at this
  obtain ⟨al1, al2⟩ := along_ok (env := oE st.data (a.call rt S m0) [.red] [⟨(W, 38400), 8 * j, 25608⟩] [⟨(P.polys, 38400), 24 * j, 24⟩, ⟨(a.wb.1, 24 * a.wb.2), 24 * j, 24⟩, ⟨(a.wb.1, 24 * a.wb.2), 24 * keccakAlong j 2, 24⟩] (k + 0)) hj G.rcx
  have hWne : ∀ {b : Region}, b ∈ P.blocks a.claim.point.length → (W, 38400) ≠ b := fun hb ↦ ne_bl A.run (l := [(C, 38400)]) rfl hb
  have hCne : ∀ {b : Region}, b ∈ (W, 38400) :: P.blocks a.claim.point.length → (C, 38400) ≠ b := fun hb ↦ ne_bl A.run (l := []) rfl hb
  have hwb : KeptB (a.call rt S m0) ((C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length) (a.wb.1, 24 * a.wb.2) := (ww hj).2.1
  have hwbr : (a.wb.1, 24 * a.wb.2) ∈ (a.call rt S m0).rs := by
    unfold LCall.rs claimBlocks
    rw [ite_eq_right (show ¬(a.call rt S m0).wb.2 = 0 by show ¬a.wb.2 = 0; omega)]
    simp [vecBlock, LayerArgs.call]
  have hWr : (W, 38400) ≠ (a.wb.1, 24 * a.wb.2) := ne_rs he A.run (by simp) hwbr
  have rcx8 : ∀ {env : Env}, env.regs .rcx = BitVec.ofNat 64 j → (s8 (.reg .rcx)).eval env = BitVec.ofNat 64 (8 * j) := fun h ↦ ev_s8 (x := .reg .rcx) h
  have rcx24 : ∀ {env : Env}, env.regs .rcx = BitVec.ofNat 64 j → (s8 (ToRound.s3 (.reg .rcx))).eval env = BitVec.ofNat 64 (24 * j) := fun h ↦ ev_s83 (x := .reg .rcx) h
  refine walkO hp he A 0 (fx := [.red]) [⟨(W, 38400), 8 * j, 25608⟩] [⟨(P.polys, 38400), 24 * j, 24⟩, ⟨(a.wb.1, 24 * a.wb.2), 24 * j, 24⟩, ⟨(a.wb.1, 24 * a.wb.2), 24 * keccakAlong j 2, 24⟩] (nw := 1) ndRun (by decide) rfl
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl (by simp), (show 0 < 25608 by decide), by show 8 * j + 25608 ≤ 38400; omega⟩)
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hbl (by simp)))), (show 0 < 24 by decide), by show 24 * j + 24 ≤ 38400; omega⟩
      · exact ⟨hwb, (show 0 < 24 by decide), by show 24 * j + 24 ≤ 24 * a.wb.2; omega⟩
      · exact ⟨hwb, (show 0 < 24 by decide), by show 24 * keccakAlong j 2 + 24 ≤ 24 * a.wb.2; omega⟩)
    (List.pairwise_singleton _ _) (fun x hx y hy ↦ by
      obtain rfl := List.mem_singleton.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact hWne (hbl (by simp))
      · exact hWr
      · exact hWr)
    ⟨G.r13, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩ ⟨vecOk_lit (fun _ _ ↦ rfl) G.mm6, vecOk_ln (fun _ _ ↦ rfl) ?_, trivial⟩ trivial trivial fun T hT s1 W1 b1 E1 ↦ ?_
  · exact al_ok (b := W + BitVec.ofNat 64 (8 * j)) (n := 25608) rfl (by rw [ev_add, rcx8 G.rcx]; exact congrArg (· + _) H.rbx)
  · exact al_ok (b := P.polys + BitVec.ofNat 64 (24 * j)) (n := 24) rfl (by rw [ev_add, fe (c := a.call rt S m0) H.sk.words3.polys, rcx24 G.rcx])
  · exact al_ok (b := a.wb.1 + BitVec.ofNat 64 (24 * j)) (n := 24) rfl (by rw [ev_add, fe (c := a.call rt S m0) H.sk.words0.weights, rcx24 G.rcx])
  · exact al_ok (b := a.wb.1 + BitVec.ofNat 64 (24 * keccakAlong j 2)) (n := 24) rfl
      (by rw [ev_add, fe (c := a.call rt S m0) H.sk.words0.weights, ev_s83 al1])
  · obtain ⟨k0, k1, k2, k3, k4, k5⟩ := H.kappa.1
    rw [lf8] at k5
    intro i hi
    have hi : i < 2 := hi
    interval_cases i
    · exact G.mm7.1.trans (fe (c := a.call rt S m0) k4).symm
    · exact G.mm7.2.trans (fe (c := a.call rt S m0) k5).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  rotate_left
  · have := W1.conds (.cmp .eq .W64 (.reg .rcx) (.lit 1600), true) (by simp [toNP])
    rw [ev_eq, show (Sym.reg .rcx).eval _ = reg st.data .rcx from rfl, G.rcx, ev_lit, beq_iff_eq] at this
    have := congrArg BitVec.toNat this
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by change ¬ j = 1600; omega)
  · have := W1.conds (.not (.cmp .ult .W64 alongS (.lit 1600)), true) (by simp [toNP])
    rw [show (SBool.not (.cmp .ult .W64 alongS (.lit 1600))).eval _ = !(SBool.cmp .ult .W64 alongS (.lit 1600)).eval _ from rfl, ev_ult, al1, ev_lit,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), decide_eq_true (show keccakAlong j 2 < 1600 % 2 ^ 64 from al2)] at this
    cases this
  -- The weight is copied, the constant is in the frame.
  have A1 := W1.at he A (fun q ⟨y, hy, b, n, hb, hq⟩ ↦ by
    obtain rfl := List.mem_singleton.mp hy
    cases hb
    exact ours_of_w (b := (W, 38400)) (.inl (by simp)) (sub_in (by show 8 * j + 25608 ≤ 38400; omega) hq)) (.inl rfl) rfl
  have E1a := E1 ((C, 38400) :: P.blocks a.claim.point.length) fun b hb ↦ ⟨.inl (by simp only [List.mem_cons] at hb ⊢; tauto), fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    rcases List.mem_cons.mp hb with rfl | hb
    · exact fun e ↦ hCne (List.mem_cons_self ..) e.symm
    · exact hWne hb⟩
  have row1 : ColsAt s1.data.dmem W 3 (wCol a x.s) (j + 1) := by
    refine ColsAt.step W1 (b := (W, 38400)) (r := 2) H.row rfl (by rw [show 12800 * (3 - 1) + 8 = 25608 by decide]; rfl) (A.run.frame.2.2.1.2.2 _ (A.run.blocks (W, 38400) (by simp)).1).2.1 (show 12800 * 3 ≤ 38400 by decide) hj (fun q hq ↦ A.run.blk_keep he (b := (W, 38400)) (by simp) hq) fun t ht ↦ ?_
    have hwt : ∀ t < 3, WordAt st.data.dmem (P.polys + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 (8 * t)) 8 (((weightPolys (basisAt x.s) a.claim).getD j fun _ ↦ 0) t).toNat := H.sk.field.polys j hj
    have hb2 : (oE st.data (a.call rt S m0) [.red] [⟨(W, 38400), 8 * j, 25608⟩] [⟨(P.polys, 38400), 24 * j, 24⟩, ⟨(a.wb.1, 24 * a.wb.2), 24 * j, 24⟩, ⟨(a.wb.1, 24 * a.wb.2), 24 * keccakAlong j 2, 24⟩] (k + 0)).base 2 = W + BitVec.ofNat 64 (8 * j) := rfl
    interval_cases t
    · have := W1.words (2, 0, .load 3 0 8) (by simp [toND])
      rw [hb2, ld_eval (i := 3) (b := (P.polys + BitVec.ofNat 64 (24 * j), 24)) rfl (hwt 0 (by decide))] at this
      exact this
    · have := W1.words (2, 12800, .load 3 8 8) (by simp [toND])
      rw [hb2, ld_eval (i := 3) (b := (P.polys + BitVec.ofNat 64 (24 * j), 24)) rfl (hwt 1 (by decide))] at this
      exact this
    · have := W1.words (2, 25600, .load 3 16 8) (by simp [toND])
      rw [hb2, ld_eval (i := 3) (b := (P.polys + BitVec.ofNat 64 (24 * j), 24)) rfl (hwt 2 (by decide))] at this
      exact this
  obtain ⟨S1, hm1, hmore1⟩ := W1.raw
  simp only [toND, Bool.and_eq_true] at hmore1
  obtain ⟨hspl, hcn⟩ := hmore1
  set y : E := (roundData a x.s).constant j with hy
  have hel : SplitAt s1.data.dmem (lf m0 11456) (lf m0 11472) y := by
    have hgd : ∀ i < 1600, (roundData a x.s).weights.getD i 0 = a.claim.weights.getD i 0 := fun i _ ↦ by
      show a.claim.weights.toArray.getD i 0 = _
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
    rw [hy, ProverAsm.Model.KeccakGkr.Layer.RoundData.constant, hgd j hj, hgd _ al2]
    exact kcon_at (c := a.call rt S m0) hspl H.kappa.1 (b4 := (a.wb.1 + BitVec.ofNat 64 (24 * j), 24)) (b5 := (a.wb.1 + BitVec.ofNat 64 (24 * keccakAlong j 2), 24)) rfl rfl (ww hj).1 (ww al2).1 hm1
  have kap1 := H.kappa.1.congr (E1a.fr (R := [(1648, 1680), (1840, 1856)]) (by decide)) (by decide)
  have mm1 : lane64 (s1.data.zmms.get512 .mm6) 0 = BitVec.ofNat 64 gSpillLo ∧ lane64 (s1.data.zmms.get512 .mm6) 1 = BitVec.ofNat 64 gSpillHi := by
    simp only [cnM, Bool.and_eq_true] at hcn
    obtain ⟨⟨⟨l0, l1⟩, -⟩, -⟩ := hcn
    obtain ⟨_, p0, e0⟩ := laneIs_get l0 (by decide) hm1
    obtain ⟨_, p1, e1⟩ := laneIs_get l1 (by decide) hm1
    rw [of_decide_eq_true p0] at e0
    rw [of_decide_eq_true p1] at e1
    exact ⟨e0, e1⟩
  have k5' := H.kappa.1.2.2.2.2.2
  rw [lf8] at k5'
  have mm2 : lane64 (s1.data.zmms.get512 .mm7) 0 = (toF (kappaOf x.s)).c0 ^^^ (toF (kappaOf x.s)).c2 ∧ lane64 (s1.data.zmms.get512 .mm7) 1 = (toF (kappaOf x.s)).c1 ^^^ (toF (kappaOf x.s)).c2 := by
    simp only [cnM, Bool.and_eq_true] at hcn
    obtain ⟨⟨⟨-, -⟩, l0⟩, l1⟩ := hcn
    obtain ⟨_, p0, e0⟩ := laneIs_get l0 (by decide) hm1
    obtain ⟨_, p1, e1⟩ := laneIs_get l1 (by decide) hm1
    rw [of_decide_eq_true p0] at e0
    rw [of_decide_eq_true p1] at e1
    exact ⟨e0.trans (fe (c := a.call rt S m0) H.kappa.1.2.2.2.2.1), e1.trans (fe (c := a.call rt S m0) k5')⟩
  have g : ∀ r ∈ [Reg64.rbx, .rcx, .r8, .r9, .r10, .r15], reg s1.data r = reg st.data r := fun r hr ↦ W1.regs (r, .reg r) (by
    simp only [toND, same, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have gcx : reg s1.data .rcx = BitVec.ofNat 64 j := (g .rcx (by simp)).trans G.rcx
  have sk1 := H.sk.eff E1a (by decide) fun _ h ↦ List.mem_cons_of_mem _ h
  have hev : ∀ t < 3, ∀ {fx : List Fx} {w r : List Region} {ret : BitVec 64}, (e0 t).eval (sE s1.data (a.call rt S m0) fx w r ret) = toLimbs (toF y) t := fun t ht fx w r ret ↦ by
    obtain ⟨h0, h1, h2⟩ := hel
    rw [lf8] at h1
    interval_cases t
    · exact fe (c := a.call rt S m0) h0
    · exact fe (c := a.call rt S m0) h1
    · exact fe (c := a.call rt S m0) h2
  have hbs : KeptB (a.call rt S m0) ((C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length) (P.basis, 147456) := .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hbl (by simp))))
  refine walkO hp he A1 0 (fx := [.red]) [⟨(C, 38400), 8 * j, 25608⟩] [⟨(P.basis, 147456), 0, 147456⟩] (nw := 1) neRun (by decide) rfl
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl (by simp), (show 0 < 25608 by decide), by show 8 * j + 25608 ≤ 38400; omega⟩)
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨hbs, (show 0 < 147456 by decide), (show 0 + 147456 ≤ 147456 by decide)⟩) (List.pairwise_singleton _ _)
    (fun x hx y hy ↦ by obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact hCne (List.mem_cons_of_mem _ (hbl (by simp))))
    ⟨(g .r9 (by simp)).trans G.r9, (g .r10 (by simp)).trans G.r10, ?_, trivial⟩ ⟨?_, trivial⟩ ⟨vecOk_lit (fun _ _ ↦ rfl) mm1, vecOk_ln (fun _ _ ↦ rfl) ?_, trivial⟩ trivial (allOf_of fun q hq ↦ ?_) fun T hT s2 W2 b2 E2 ↦ ?_
  · refine ((g .r8 (by simp)).trans G.r8).trans ?_
    show _ = (P.basis + BitVec.ofNat 64 0) + BitVec.ofInt 64 16
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · exact al_ok (b := C + BitVec.ofNat 64 (8 * j)) (n := 25608) rfl (by rw [ev_add, rcx8 gcx]; exact congrArg (· + _) ((g .r15 (by simp)).trans H.r15))
  · intro i hi
    have hi : i < 2 := hi
    have k5 := kap1.2.2.2.2.2
    rw [lf8] at k5
    interval_cases i
    · exact mm2.1.trans (fe (c := a.call rt S m0) kap1.2.2.2.2.1).symm
    · exact mm2.2.trans (fe (c := a.call rt S m0) k5).symm
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact tpI_lt (x := toF y) (fun t ht ↦ hev t ht) (List.mem_range.mp ht)
  have hb : ∃ b, T = toNE b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    exact hT.elim (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩
  obtain ⟨b, rfl⟩ := hb
  have E2a : Eff (a.call rt S m0) ((W, 38400) :: P.blocks a.claim.point.length) [(0, 16)] s1.data.dmem s2.data.dmem := E2 ((W, 38400) :: P.blocks a.claim.point.length) fun b hb ↦ ⟨.inl (by simp only [List.mem_cons] at hb ⊢; tauto), fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact hCne hb⟩
  have con1 : ColsAt s1.data.dmem C 3 (kCol a x.s) j := H.con.same (b := (C, 38400)) (E1a.blk (List.mem_cons_self ..)) (show 12800 * 3 ≤ 38400 by decide) (by omega)
  have con2 : ColsAt s2.data.dmem C 3 (kCol a x.s) (j + 1) := by
    refine ColsAt.step W2 (b := (C, 38400)) (r := 2) con1 rfl (by rw [show 12800 * (3 - 1) + 8 = 25608 by decide]; rfl) (A.run.frame.2.2.1.2.2 _ (A.run.blocks (C, 38400) (by simp)).1).2.1 (show 12800 * 3 ≤ 38400 by decide) hj (fun q hq ↦ A1.run.blk_keep he (b := (C, 38400)) (by simp) hq) fun t ht ↦ ?_
    have tv := tpS_val (r := 3) (tb := basisAt x.s) (env := oE s1.data (a.call rt S m0) [.red] [⟨(C, 38400), 8 * j, 25608⟩] [⟨(P.basis, 147456), 0, 147456⟩] (k + 0)) (x := toF y) (fun t ht ↦ hev t ht) (fun i hi b hb t ht ↦ by
      have hf := sk1.field.field.2.2.2.2.1.2 (768 * i + 3 * b + t) (by omega)
      simp only [show (768 * i + 3 * b + t) / 768 = i by omega, show (768 * i + 3 * b + t) % 768 / 3 = b by omega, show (768 * i + 3 * b + t) % 3 = t by omega, show 8 * (768 * i + 3 * b + t) = 6144 * i + 24 * b + 8 * t by omega] at hf
      exact ld_eval (i := 3) (b := (P.basis + BitVec.ofNat 64 0, 147456)) rfl (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hf)) t ht
    have hb2 : (oE s1.data (a.call rt S m0) [.red] [⟨(C, 38400), 8 * j, 25608⟩] [⟨(P.basis, 147456), 0, 147456⟩] (k + 0)).base 2 = C + BitVec.ofNat 64 (8 * j) := rfl
    have hkc : kCol a x.s j t = (ProverAsm.Model.KeccakGkr.Clmul.PowerBasis.toPoly (basisAt x.s) (toF y) t).toNat := rfl
    rw [hkc, ← tv]
    interval_cases t
    · have := W2.words (2, 0, tpS e0 3 0 24) (List.mem_cons_self ..)
      rw [hb2] at this
      exact this
    · have := W2.words (2, 12800, tpS e0 3 1 24) (by unfold toNE; simp only [List.mem_cons, true_or, or_true])
      rw [hb2] at this
      exact this
    · have := W2.words (2, 25600, tpS e0 3 2 24) (by unfold toNE; simp only [List.mem_cons, true_or, or_true])
      rw [hb2] at this
      exact this
  have hcd : (SBool.cmp .eq .W64 (sA (.reg .rcx) (.lit 1)) (.lit 1600)).eval _ = b := W2.conds (.cmp .eq .W64 (sA (.reg .rcx) (.lit 1)) (.lit 1600), b) (by simp [toNE])
  have hcx1 : (sA (.reg .rcx) (.lit 1)).eval (oE s1.data (a.call rt S m0) [.red] [⟨(C, 38400), 8 * j, 25608⟩] [⟨(P.basis, 147456), 0, 147456⟩] (k + 0)) = BitVec.ofNat 64 (j + 1) := by
    rw [ev_add, show (Sym.reg .rcx).eval _ = reg s1.data .rcx from rfl, gcx, ev_lit, ofNat_add64]
  have hbj : b = decide (j + 1 = 1600) := by
    rw [← hcd]
    refine (ProverAsm.Whir.X64.FoldRows.eq64 _ _).trans ?_
    rw [hcx1, ev_lit, Bool.beq_eq_decide_eq]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have gg : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ (toNE b).regs → reg s2.data r = v.eval _ := fun h ↦ W2.regs _ h
  refine cont b s2 ⟨⟨_, b2, W2.stop⟩, (gg (r := .rbx) (v := .reg .rbx) (by simp [toNE])).trans ((g .rbx (by simp)).trans H.rbx), (gg (r := .r15) (v := .reg .r15) (by simp [toNE])).trans ((g .r15 (by simp)).trans H.r15),
    sk1.eff E2a (by decide) fun _ h ↦ List.mem_cons_of_mem _ h, (H.early.eff E1a (by decide)).eff E2a (by decide),
    fwSame (E2a.fr (R := [(832, 840)]) (by decide)) (by decide) (fwSame (E1a.fr (R := [(832, 840)]) (by decide)) (by decide) H.sums),
    ⟨kap1.congr (E2a.fr (R := [(1648, 1680), (1840, 1856)]) (by decide)) (by decide), fwSame (E2a.fr (R := [(1000, 1008)]) (by decide)) (by decide) (fwSame (E1a.fr (R := [(1000, 1008)]) (by decide)) (by decide) H.kappa.2)⟩,
    (H.s.congr (E1a.fr (R := [(49856, 49880)]) (by decide)) (by decide)).congr (E2a.fr (R := [(49856, 49880)]) (by decide)) (by decide),
    row1.same (b := (W, 38400)) (E2a.blk (List.mem_cons_self ..)) (show 12800 * 3 ≤ 38400 by decide) (by omega), con2⟩ hbj fun hbf ↦ ?_
  subst hbf
  refine ⟨(gg (r := .rcx) (v := sA (.reg .rcx) (.lit 1)) (by simp [toNE])).trans hcx1, (gg (r := .r13) (v := fL 320) (by simp [toNE])).trans (fe' (c := a.call rt S m0) sk1.words0.nWeights), ?_,
    gg (r := .r9) (v := .lit 24) (by simp [toNE]), gg (r := .r10) (v := .lit 147456) (by simp [toNE]), ?_, ?_⟩
  · refine (gg (r := .r8) (v := .ptr 3 16) (by simp [toNE])).trans ?_
    show (P.basis + BitVec.ofNat 64 0) + BitVec.ofInt 64 16 = _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  all_goals
    obtain ⟨S2, hm2, hmore2⟩ := W2.raw
    simp only [toNE, Bool.false_or, cnM, Bool.and_eq_true] at hmore2
    obtain ⟨⟨⟨l0, l1⟩, l2⟩, l3⟩ := hmore2
  · obtain ⟨_, p0, e0⟩ := laneIs_get l0 (by decide) hm2
    obtain ⟨_, p1, e1⟩ := laneIs_get l1 (by decide) hm2
    rw [of_decide_eq_true p0] at e0
    rw [of_decide_eq_true p1] at e1
    exact ⟨e0, e1⟩
  · obtain ⟨_, p0, e0⟩ := laneIs_get l2 (by decide) hm2
    obtain ⟨_, p1, e1⟩ := laneIs_get l3 (by decide) hm2
    rw [of_decide_eq_true p0] at e0
    rw [of_decide_eq_true p1] at e1
    have k5 := kap1.2.2.2.2.2
    rw [lf8] at k5
    exact ⟨e0.trans (fe (c := a.call rt S m0) kap1.2.2.2.2.1), e1.trans (fe (c := a.call rt S m0) k5)⟩

/-- **All positions**: from the loop's head to its end. -/
theorem NewAt.loop (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (hw : a.claim.weights.length = 1600) {W C : BitVec 64}
    (cont : ∀ st', NewAt k rt S a d m0 lines P x sp pf pv W C 3583 1600 st' → Goes k s0 M st') :
    ∀ {n j : Nat} {st : MachineState}, j + n = 1600 → 0 < n → NewAt k rt S a d m0 lines P x sp pf pv W C 3470 j st → NewRegs P x.s j st.data → Goes k s0 M st := by
  intro n
  induction n with
  | zero => exact fun _ h ↦ absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    intro j st hjn _ H G
    refine H.turn hp he hw G (by omega) fun b st' H' hb hG ↦ ?_
    cases b with
    | true =>
      have e : j + 1 = 1600 := of_decide_eq_true hb.symm
      rw [e] at H'
      exact cont st' H'
    | false => exact ih (by omega) (by have := of_decide_eq_false hb.symm; omega) H' (hG rfl)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewAt.turn
