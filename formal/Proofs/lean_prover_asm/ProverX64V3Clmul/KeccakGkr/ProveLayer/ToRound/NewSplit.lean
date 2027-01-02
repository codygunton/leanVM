module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewLoop
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.EvalCall
import ProverAsm.Heavy

/-!
# `Round::new` in `prove_layer`: the evaluation's tables and the split constants (x86-64)

- `SpAt j`: the head of the second loop (`3601`), with the split constants of `j` weights done;
- `new_eval`: from the first loop's end (`3583`) to `SpAt 0`; `SpAt.turn`: a weight;
- `RoundAt`: the state at `3666`, the `Round` built; `new_round`: from `SkipCut` (`3418`) to it, or a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF toE_toF fieldOf basisAt toPolyWords weightPolys rowWords)
open ProverAsm.Model.KeccakGkr.Clmul (PowerBasis.toPoly)
open ProverAsm.Model.KeccakGkr.Power
open ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Layer.FoldPass (splitS splitS_toNat' ConstsOk)
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.Trace (wordAt_of_bytesAt)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round

@[expose] public section

/-- Column `t` of weight `i`'s split constants. -/
def spCol (a : LayerArgs) (s : E) (i t : Nat) : Nat := (fieldOf (basisAt s) s).split (toPolyWords (basisAt s) (a.claim.weights.getD i 0)) (t / 3) (t % 3)

/-- **The head of the second loop** (`3601`) with `j` weights done. -/
structure SpAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (W C V B : BitVec 64) (i j : Nat) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((V, 115200) :: (B, 442368) :: (C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length) sp pf pv σ i st
  rbx : reg st.data .rbx = W
  r15 : reg st.data .r15 = C
  r12 : reg st.data .r12 = V
  r13 : reg st.data .r13 = reg m0 .rcx
  sk : SkHeld a d m0 P x st.data
  early : Early m0 st.data
  sums : FW m0 st.data 832 P.sums.toNat
  kappa : KarAt st.data.dmem (lf m0 1648) (lf m0 1840) (lf m0 1664) (kappaOf x.s) ∧ FW m0 st.data 1000 (toF (kappaOf x.s)).c2.toNat
  evalW : FW m0 st.data 11456 72 ∧ FW m0 st.data 11464 B.toNat ∧ FW m0 st.data 11472 72
  eval : EvalAt st.data.dmem B x.s 72
  row : ColsAt st.data.dmem W 3 (wCol a x.s) 1600
  con : ColsAt st.data.dmem C 3 (kCol a x.s) 1600
  split : ColsAt st.data.dmem V 9 (spCol a x.s) j

/-- The registers at the loop's head. -/
structure SpRegs (s : E) (j : Nat) (m : MachineData) : Prop where
  rax : reg m .rax = BitVec.ofNat 64 j
  mm0 : lane64 (m.zmms.get512 .mm0) 0 = BitVec.ofNat 64 ((fieldOf (basisAt s) s).modulus 0)
  mm1 : lane64 (m.zmms.get512 .mm1) 0 = BitVec.ofNat 64 ((fieldOf (basisAt s) s).modulus 1)
  mm2 : lane64 (m.zmms.get512 .mm2) 0 = BitVec.ofNat 64 ((fieldOf (basisAt s) s).modulus 2)
  mm3 : lane64 (m.zmms.get512 .mm3) 0 = BitVec.ofNat 64 ((fieldOf (basisAt s) s).barrett 2)

/-- The blocks from `3666` on. -/
abbrev p3 (P : Ptrs2) (B V C : BitVec 64) : Ptrs3 := ⟨P, 0, B, V, C⟩

/-- **The `Round` is built** (`3666`). -/
structure RoundAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C : BitVec 64) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length) sp pf pv σ 3666 st
  r13 : reg st.data .r13 = reg m0 .rcx
  sk : SkHeld a d m0 P x st.data
  early : Early m0 st.data
  new : NewHeld a m0 (p3 P B V C) x.s st.data

end

public section

/-! ## Values -/

theorem wCol_eq {a : LayerArgs} (s : E) {i : Nat} (hi : i < a.claim.weights.length) (t : Nat) : wCol a s i t = toPolyWords (basisAt s) (a.claim.weights.getD i 0) t := by
  unfold wCol weightPolys
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem row_at {tb : ℕ → ℕ → ProverAsm.Model.KeccakGkr.Clmul.Limbs} {f : Nat → E} {i t : Nat} (hi : i < 1600) (ht : t < 3) : rowWords tb f (1600 * t + i) = toPolyWords tb (f i) t := by
  have h := get_setRow (width := keccakBits) hi (fun _ ↦ 0) (fun j ↦ toPolyWords tb (f j)) ht
  unfold ProverAsm.Model.KeccakGkr.Power.get at h
  rw [Nat.mul_comm]
  exact h

theorem split_congr (F : PowerField) {c c' : Nat → Nat} (h : ∀ k < 3, c k = c' k) {k m : Nat} (hm : m < 3) : F.split c k m = F.split c' k m := by
  unfold PowerField.split
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  rcases k with _ | _ | k
  · exact h m hm
  · rfl
  · rfl

theorem splitRow_at {a : LayerArgs} {s : E} {i t : Nat} (hi : i < 1600) (ht : t < 9) :
    (fieldOf (basisAt s) s).splitRow (rowWords (basisAt s) fun j ↦ (roundData a s).weights.getD j 0) keccakBits (1600 * t + i) = spCol a s i t := by
  unfold PowerField.splitRow spCol
  rw [show keccakBits = 1600 from rfl, ite_eq_left (show 1600 * t + i < 9 * 1600 by omega), show (1600 * t + i) / (3 * 1600) = t / 3 by omega, show (1600 * t + i) % (3 * 1600) / 1600 = t % 3 by omega,
    show (1600 * t + i) % (3 * 1600) % 1600 = i by omega]
  refine split_congr _ (fun k hk ↦ ?_) (Nat.mod_lt _ (by decide))
  show rowWords _ _ (k * 1600 + i) = _
  rw [Nat.mul_comm, row_at hi hk]
  show toPolyWords _ (a.claim.weights.toArray.getD i 0) k = _
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

section
variable [Host] {k : Nat} {rt : Runtime} {S Si : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState}
  {st s0 : MachineState} {M : MachineState → Prop}

/-- The `PowerField`'s constants in the frame. -/
theorem SkHeld.consts {m : MachineData} (H : SkHeld a d m0 P x m) : (∀ j < 3, FW m0 m (1600 + 8 * j) ((fieldOf (basisAt x.s) x.s).modulus j) ∧ (fieldOf (basisAt x.s) x.s).modulus j < 2 ^ 64) ∧
    FW m0 m 1640 ((fieldOf (basisAt x.s) x.s).barrett 2) ∧ (fieldOf (basisAt x.s) x.s).barrett 2 < 2 ^ 64 := by
  obtain ⟨-, -, h1, h2, -, h3, h4⟩ := H.field.field
  refine ⟨fun j hj ↦ ⟨?_, h3 j hj⟩, ?_, h4⟩
  · have := h1.2 j hj
    rwa [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, lf_add, lf_add, show 1552 + 48 + 8 * j = 1600 + 8 * j by omega] at this
  · rwa [show (88#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl, lf_add] at h2

/-- **The evaluation's tables** (`3583` to `3601`). -/
theorem NewAt.toEval (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) {Se : Nat} (hev : PolyEvalAt rt Se) (hSe : Fits (a.call rt S m0) (Se + 6752)) {W C : BitVec 64}
    (H : NewAt k rt S a d m0 lines P x sp pf pv W C 3583 1600 st) (cont : ∀ st' V B, SpAt k rt S a d m0 lines P x sp pf pv W C V B 3601 0 st' → SpRegs x.s 0 st'.data → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  refine walk0 hp he A 3588 (fx := []) nfRun (by decide) fun T hT s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have h1 := W1.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E1 : Eff (a.call rt S m0) ((C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length) [(0, 16)] st.data.dmem s1.data.dmem := E1 _ fun _ h ↦ .inl h
  refine evalG (o := 11472) (os := 49872) (n := 72) (s := x.s) hev hSe he h1 ((W1.regs (.rdi, .ptr 0 11472) (by simp [toNF])).trans (ev_ptr0 (c := a.call rt S m0) 11472))
    ((W1.regs (.rsi, .ptr 0 49872) (by simp [toNF])).trans (ev_ptr0 (c := a.call rt S m0) 49872)) (W1.regs (.rdx, .lit 72) (by simp [toNF])) (by decide) (by decide) (by decide) (by decide)
    (by have := H.s.congr (E1.fr (R := [(49856, 49880)]) (by decide)) (by decide); exact lf_eq (a.call rt S m0) 49856 ▸ this) call_3587
    fun s2 σ2 B A2 sv2 E2 w1 w2 w3 hev2 ↦ ?_
  have E2 : Eff (a.call rt S m0) ((C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length) [(0, 16), (11472, 11496)] s1.data.dmem s2.data.dmem := E2 _ fun _ h ↦ .inl h
  refine walk0 hp he A2 3591 (fx := [.got "calloc"]) ngRun (by decide) fun T hT s3 W3 b3 E3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have h3 := W3.call he A2 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E3 : Eff (a.call rt S m0) ((B, 442368) :: (C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length) [(0, 16)] s2.data.dmem s3.data.dmem := E3 _ fun _ h ↦ .inl h
  refine callocG L.calloc L.fits he h3 (n := 115200) (by rw [show reg s3.data .rdi = _ from W3.regs (.rdi, .lit 115200) (by simp [toNG]), show reg s3.data .rsi = _ from W3.regs (.rsi, .lit 1) (by simp [toNG])]
                                                         exact (by decide : (BitVec.ofNat 64 115200).toNat * (BitVec.ofNat 64 1).toNat = 115200)) (by decide) (fun s4 N4 ↦ ?_) fun s4 N4 _ ↦ ?_
  · obtain ⟨σ4, a4⟩ := N4.at_
    refine walk0 hp he a4 0 (fx := []) nhRun (by decide) fun T hT s5 W5 b5 E5 ↦ ?_
    rcases List.mem_cons.mp hT with rfl | hT
    · have := W5.conds (raxZ, false) (by simp [toNH])
      rw [raxZ_ev, show (oE _ (a.call rt S m0) _ _ _ _).regs .rax = _ from N4.rax] at this
      cases this
    · obtain rfl := List.mem_singleton.mp hT
      exact refuse hp he (i := 10579) ⟨b5, W5.stop⟩ nh0Run call_3590 rfl N4.null a4.pc W5.reach N4.why
  obtain ⟨σ4, a4⟩ := N4.at_
  generalize hV : reg s4.data .rax = V at *
  have E4 : Eff (a.call rt S m0) ((B, 442368) :: (C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length) [(0, 16)] s3.data.dmem s4.data.dmem := N4.eff _ fun _ h ↦ .inl h
  refine walk0 hp he a4 0 (fx := []) nhRun (by decide) fun T hT s5 W5 b5 E5 ↦ ?_
  rcases List.mem_cons.mp hT with rfl | hT
  swap
  · obtain rfl := List.mem_singleton.mp hT
    have := W5.conds (raxZ, true) (by simp [toNull])
    rw [raxZ_ev, show (oE _ (a.call rt S m0) _ _ _ _).regs .rax = _ from hV] at this
    exact absurd (eq_of_beq this) (hV ▸ N4.ne)
  have E5 : Eff (a.call rt S m0) ((B, 442368) :: (C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length) [(0, 16)] s4.data.dmem s5.data.dmem := E5 _ fun _ h ↦ .inl (List.mem_cons_of_mem _ h)
  have E345 := (E3.trans E4).trans E5
  have E0 := (E1.mono (W' := [(0, 16), (11472, 11496)]) (fun _ h ↦ h) (by decide)).trans E2 |>.trans (E345.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide))
  have sk4 := ((((H.sk.eff E1 (by decide) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)).eff E2 (by decide) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)).eff E3 (by decide) fun _ h ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))).eff E4 (by decide) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  have ea4 := (((H.early.eff E1 (by decide)).eff E2 (by decide)).eff E3 (by decide)).eff E4 (by decide)
  obtain ⟨cm, cb, -⟩ := sk4.consts
  have g : ∀ {r : Reg64}, calleeSaved r = true → r = .rbx ∨ r = .r15 → reg s5.data r = reg st.data r := fun {r} h hr ↦ by
    have e1 : reg s1.data r = reg st.data r := W1.regs (r, .reg r) (by rcases hr with rfl | rfl <;> simp [toNF])
    have e3 : reg s3.data r = reg s2.data r := W3.regs (r, .reg r) (by rcases hr with rfl | rfl <;> simp [toNG])
    have e5 : reg s5.data r = reg s4.data r := W5.regs (r, .reg r) (by rcases hr with rfl | rfl <;> simp [toNH])
    rw [e5, N4.saved r h, e3, sv2 r h, e1]
  have ww : ∀ {o v : Nat}, inR [(11456, 11480)] o 8 = true → WordAt s2.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 v → FW m0 s5.data o v := fun ho h ↦
    fwSame (E345.fr (R := [(11456, 11480)]) (by decide)) ho ((lf_eq (a.call rt S m0) _).symm ▸ h)
  refine cont s5 V B ⟨⟨_, b5, W5.stop⟩, (g rfl (.inl rfl)).trans H.rbx, (g rfl (.inr rfl)).trans H.r15, (W5.regs (.r12, .reg .rax) (by simp [toNH])).trans hV, (W5.regs (.r13, fL 1824) (by simp [toNH])).trans (fe (c := a.call rt S m0) ea4.scratch),
    sk4.eff E5 (by decide) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)), ea4.eff E5 (by decide), fwSame (E0.fr (R := [(832, 840)]) (by decide)) (by decide) H.sums,
    ⟨H.kappa.1.congr (E0.fr (R := [(1648, 1680), (1840, 1856)]) (by decide)) (by decide), fwSame (E0.fr (R := [(1000, 1008)]) (by decide)) (by decide) H.kappa.2⟩, ⟨ww (by decide) w1, ww (by decide) w2, ww (by decide) w3⟩,
    elemsSame (E345.blk (b := (B, 442368)) (List.mem_cons_self ..)) hev2 fun i hi ↦ inRange_at (by omega), H.row.same (b := (W, 38400)) (E0.blk (by simp)) (show 12800 * 3 ≤ 38400 by decide) (by decide),
    H.con.same (b := (C, 38400)) (E0.blk (by simp)) (show 12800 * 3 ≤ 38400 by decide) (by decide), .zero⟩ ?_
  obtain ⟨S', hm, hmore⟩ := W5.raw
  simp only [toNH, spM, Bool.and_eq_true] at hmore
  obtain ⟨⟨⟨l0, l1⟩, l2⟩, l3⟩ := hmore
  have gl : ∀ {r : RegMm} {o v : Nat}, laneIs S' r 0 (· = fL o) = true → FW m0 s4.data o v → lane64 (s5.data.zmms.get512 r) 0 = BitVec.ofNat 64 v := fun h hw ↦ by
    obtain ⟨_, p, e⟩ := laneIs_get h (by decide) hm
    rw [of_decide_eq_true p] at e
    exact e.trans (fe' (c := a.call rt S m0) hw)
  exact ⟨W5.regs (.rax, .lit 0) (by simp [toNH]), gl l0 (cm 0 (by decide)).1, gl l1 (cm 1 (by decide)).1, gl l2 (cm 2 (by decide)).1, gl l3 cb⟩

/-- **A weight** of the loop at `3601`. -/
theorem SpAt.turn (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (hw : a.claim.weights.length = 1600) {W C V B : BitVec 64} {j : Nat} (H : SpAt k rt S a d m0 lines P x sp pf pv W C V B 3601 j st)
    (G : SpRegs x.s j st.data) (hj : j < 1600)
    (cont : ∀ b st', SpAt k rt S a d m0 lines P x sp pf pv W C V B (if b then 3652 else 3601) (j + 1) st' → b = decide (j + 1 = 1600) → (b = false → SpRegs x.s (j + 1) st'.data) → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have hVne : ∀ {b : Region}, b ∈ (B, 442368) :: (C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length → (V, 115200) ≠ b := fun hb ↦ ne_bl A.run (l := []) rfl hb
  obtain ⟨cm, cb, cbl⟩ := H.sk.consts
  have rax8 : ∀ {env : Env}, env.regs .rax = BitVec.ofNat 64 j → (s8 (.reg .rax)).eval env = BitVec.ofNat 64 (8 * j) := fun h ↦ ev_s8 (x := .reg .rax) h
  have one : ∀ {env : Env} {r : RegMm} {o v : Nat}, lane64 (st.data.zmms.get512 r) 0 = BitVec.ofNat 64 v → (fL o).eval env = BitVec.ofNat 64 v → ∀ i (hi : i < [fL o].length), lane64 (st.data.zmms.get512 r) i = ([fL o][i]).eval env :=
    fun h1 h2 i hi ↦ by
      obtain rfl : i = 0 := by simpa using hi
      exact h1.trans h2.symm
  refine walkO hp he A 0 (fx := []) [⟨(V, 115200), 8 * j, 102408⟩] [⟨(W, 38400), 8 * j, 25608⟩] (nw := 1) niRun (by decide) rfl
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl (by simp), (show 0 < 102408 by decide), by show 8 * j + 102408 ≤ 115200; omega⟩)
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl (by simp), (show 0 < 25608 by decide), by show 8 * j + 25608 ≤ 38400; omega⟩) (List.pairwise_singleton _ _)
    (fun x hx y hy ↦ by obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact hVne (by simp))
    trivial ⟨al_ok (b := V + BitVec.ofNat 64 (8 * j)) (n := 102408) rfl (by rw [ev_add, rax8 G.rax]; exact congrArg (· + _) H.r12), al_ok (b := W + BitVec.ofNat 64 (8 * j)) (n := 25608) rfl (by rw [ev_add, rax8 G.rax]; exact congrArg (· + _) H.rbx), trivial⟩
    ⟨vecOk_ln (fun _ _ ↦ rfl) (one G.mm0 (fe' (c := a.call rt S m0) (cm 0 (by decide)).1)), vecOk_ln (fun _ _ ↦ rfl) (one G.mm1 (fe' (c := a.call rt S m0) (cm 1 (by decide)).1)),
      vecOk_ln (fun _ _ ↦ rfl) (one G.mm2 (fe' (c := a.call rt S m0) (cm 2 (by decide)).1)), vecOk_ln (fun _ _ ↦ rfl) (one G.mm3 (fe' (c := a.call rt S m0) cb)), trivial⟩ trivial trivial fun T hT s1 W1 b1 E1 ↦ ?_
  have hrx : (Sym.reg .rax).eval (oE st.data (a.call rt S m0) [] [⟨(V, 115200), 8 * j, 102408⟩] [⟨(W, 38400), 8 * j, 25608⟩] (k + 0)) = BitVec.ofNat 64 j := G.rax
  have dead : ∀ {n : Nat}, j < n → n < 2 ^ 64 → (SBool.cmp .eq .W64 (.reg .rax) (.lit n)).eval (oE st.data (a.call rt S m0) [] [⟨(V, 115200), 8 * j, 102408⟩] [⟨(W, 38400), 8 * j, 25608⟩] (k + 0)) ≠ true := fun h1 h2 h ↦ by
    rw [ev_eq, hrx, ev_lit, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at this
    omega
  have hb : ∃ b, T = toNI b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact absurd (W1.conds (.cmp .eq .W64 (.reg .rax) (.lit 4800), true) (by simp [toNQ])) (dead (by omega) (by decide))
    · exact absurd (W1.conds (.cmp .eq .W64 (.reg .rax) (.lit 3200), true) (by simp [toNQ])) (dead (by omega) (by decide))
  obtain ⟨b, rfl⟩ := hb
  have E1a : Eff (a.call rt S m0) ((B, 442368) :: (C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length) [(0, 16)] st.data.dmem s1.data.dmem := E1 _ fun b hb ↦ ⟨.inl (List.mem_cons_of_mem _ hb), fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact hVne hb⟩
  obtain ⟨S1, hm1, hmore1⟩ := W1.raw
  simp only [toNI, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hmore1
  obtain ⟨hsp, hco⟩ := hmore1
  have hF : ConstsOk (oE st.data (a.call rt S m0) [] [⟨(V, 115200), 8 * j, 102408⟩] [⟨(W, 38400), 8 * j, 25608⟩] (k + 0)) (fieldOf (basisAt x.s) x.s) (fL 1640) (fun t ↦ fL (1600 + 8 * t)) :=
    ⟨by rw [fe' (c := a.call rt S m0) cb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cbl], fun i hi ↦ by rw [fe' (c := a.call rt S m0) (cm i hi).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cm i hi).2]⟩
  have hcw : ∀ t < 3, (Sym.load 2 (12800 * t) 8).eval (oE st.data (a.call rt S m0) [] [⟨(V, 115200), 8 * j, 102408⟩] [⟨(W, 38400), 8 * j, 25608⟩] (k + 0)) = PowerBasis.toPoly (basisAt x.s) (toF (a.claim.weights.getD j 0)) t := fun t ht ↦ by
    have := H.row j hj t ht
    rw [wCol_eq x.s (by omega) t] at this
    refine ld_eval (i := 2) (b := (W + BitVec.ofNat 64 (8 * j), 25608)) rfl ?_
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * j + 12800 * t = 8 * (1600 * t + j) by omega]
  have sp1 : ColsAt s1.data.dmem V 9 (spCol a x.s) (j + 1) := by
    refine ColsAt.step W1 (b := (V, 115200)) (r := 1) H.split rfl (by rw [show 12800 * (9 - 1) + 8 = 102408 by decide]; rfl) (A.run.frame.2.2.1.2.2 _ (A.run.blocks (V, 115200) (by simp)).1).2.1 (show 12800 * 9 ≤ 115200 by decide) hj
      (fun q hq ↦ A.run.blk_keep he (b := (V, 115200)) (by simp) hq) fun t ht ↦ ?_
    have h := hco t ht
    split at h
    · rename_i v n hv
      rw [Bool.and_eq_true] at h
      have hw1 := wordAt_of_bytesAt (hm1.bytesAt_write (r := 1) (b := V + BitVec.ofNat 64 (8 * j)) (sz := 102408) rfl (by omega) (wroteAt_get h.1))
      rw [← Layer.RoundAdd.XorForm.eval_eq_of_check _ h.2, spS, splitS_toNat' hF hcw (show t / 3 < 3 by omega) (Nat.mod_lt _ (by decide))] at hw1
      exact hw1
    · cases h
  have hcd : (SBool.not (.cmp .eq .W64 (sA (.reg .rax) (.lit 1)) (.lit 1600))).eval _ = !b := W1.conds (.not (.cmp .eq .W64 (sA (.reg .rax) (.lit 1)) (.lit 1600)), !b) (by simp [toNI])
  have hrx1 : (sA (.reg .rax) (.lit 1)).eval (oE st.data (a.call rt S m0) [] [⟨(V, 115200), 8 * j, 102408⟩] [⟨(W, 38400), 8 * j, 25608⟩] (k + 0)) = BitVec.ofNat 64 (j + 1) := by rw [ev_add, hrx, ev_lit, ofNat_add64]
  have hbj : b = decide (j + 1 = 1600) := by
    have hcd : (SBool.cmp .eq .W64 (sA (.reg .rax) (.lit 1)) (.lit 1600)).eval _ = b := Bool.not_inj hcd
    rw [← hcd, ev_eq, hrx1, ev_lit, Bool.beq_eq_decide_eq]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have g : ∀ {r : Reg64}, r ∈ [Reg64.rbx, .r15, .r12, .r13] → reg s1.data r = reg st.data r := fun {r} hr ↦ W1.regs (r, .reg r) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [toNI])
  have sub : ∀ b' ∈ P.blocks a.claim.point.length, b' ∈ (B, 442368) :: (C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hf := E1a.fr (R := [(832, 840), (1648, 1680), (1840, 1856), (1000, 1008), (11456, 11480)]) (by decide)
  refine cont b s1 ⟨⟨_, b1, W1.stop⟩, (g (by simp)).trans H.rbx, (g (by simp)).trans H.r15, (g (by simp)).trans H.r12, (g (by simp)).trans H.r13, H.sk.eff E1a (by decide) sub, H.early.eff E1a (by decide), fwSame hf (by decide) H.sums,
    ⟨H.kappa.1.congr hf (by decide), fwSame hf (by decide) H.kappa.2⟩, ⟨fwSame hf (by decide) H.evalW.1, fwSame hf (by decide) H.evalW.2.1, fwSame hf (by decide) H.evalW.2.2⟩,
    elemsSame (E1a.blk (b := (B, 442368)) (List.mem_cons_self ..)) H.eval fun i hi ↦ inRange_at (by omega), H.row.same (b := (W, 38400)) (E1a.blk (by simp)) (show 12800 * 3 ≤ 38400 by decide) (by decide),
    H.con.same (b := (C, 38400)) (E1a.blk (by simp)) (show 12800 * 3 ≤ 38400 by decide) (by decide), sp1⟩ hbj fun hbf ↦ ?_
  subst hbf
  simp only [Bool.false_or, spM, Bool.and_eq_true] at hsp
  obtain ⟨⟨⟨l0, l1⟩, l2⟩, l3⟩ := hsp
  have gl : ∀ {r : RegMm} {o v : Nat}, laneIs S1 r 0 (· = fL o) = true → FW m0 st.data o v → lane64 (s1.data.zmms.get512 r) 0 = BitVec.ofNat 64 v := fun h hw ↦ by
    obtain ⟨_, p, e⟩ := laneIs_get h (by decide) hm1
    rw [of_decide_eq_true p] at e
    exact e.trans (fe' (c := a.call rt S m0) hw)
  exact ⟨(W1.regs (.rax, sA (.reg .rax) (.lit 1)) (by simp [toNI])).trans hrx1, gl l0 (cm 0 (by decide)).1, gl l1 (cm 1 (by decide)).1, gl l2 (cm 2 (by decide)).1, gl l3 cb⟩

/-- **All weights.** -/
theorem SpAt.loop (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (hw : a.claim.weights.length = 1600) {W C V B : BitVec 64}
    (cont : ∀ st', SpAt k rt S a d m0 lines P x sp pf pv W C V B 3652 1600 st' → Goes k s0 M st') :
    ∀ {n j : Nat} {st : MachineState}, j + n = 1600 → 0 < n → SpAt k rt S a d m0 lines P x sp pf pv W C V B 3601 j st → SpRegs x.s j st.data → Goes k s0 M st := by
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

/-- **The `Round`'s words, and the weights' row freed** (`3652` to `3666`). -/
theorem SpAt.toRound (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) {W C V B : BitVec 64} (H : SpAt k rt S a d m0 lines P x sp pf pv W C V B 3652 1600 st)
    (cont : ∀ st', RoundAt k rt S a d m0 lines P x sp pf pv B V C st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have hnw : ∀ {b : Region}, b ∈ (V, 115200) :: (B, 442368) :: (C, 38400) :: (W, 38400) :: P.blocks a.claim.point.length → NoWrap b.1 b.2 := fun hb ↦ (A.run.frame.2.2.1.2.2 _ (A.run.blocks _ hb).1).2.1
  refine walk0 hp he A 3666 (fx := [.got "free"]) njRun (by decide) fun T hT s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have h1 := W1.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E1 : Eff (a.call rt S m0) ((V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length) [(0, 16), (1152, 1232)] st.data.dmem s1.data.dmem := E1 _ fun _ h ↦ .inl (by simp only [List.mem_cons] at h ⊢; tauto)
  refine freeG L.free L.fits he h1 (b := (W, 38400)) (bl' := (V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length) ((W1.regs (.rdi, .reg .rbx) (by simp [toNJ])).trans H.rbx) (by simp)
    (((List.sublist_cons_self (W, 38400) _).cons_cons _).cons_cons _ |>.cons_cons _) (fun hb ↦ ?_) fun s2 σ2 A2 sv2 E2 ↦ ?_
  · have hn := run_nodup A.run
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn hb
    obtain ⟨⟨-, -, h2, -⟩, ⟨-, h4, -⟩, ⟨h5, -⟩, h6, -⟩ := hn
    rcases hb with h | h | h | h
    · exact h2 h.symm
    · exact h4 h.symm
    · exact h5 h.symm
    · exact h6 h
  have E2 : Eff (a.call rt S m0) ((V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length) [(0, 16)] s1.data.dmem s2.data.dmem := E2 _ fun _ h ↦ .inl h
  have E := E1.trans (E2.mono (fun _ h ↦ h) (by decide))
  have sub : ∀ b' ∈ P.blocks a.claim.point.length, b' ∈ (V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hf := E.fr (R := [(832, 840), (1648, 1680), (1840, 1856), (1000, 1008)]) (by decide)
  have hf2 := E2.fr (R := [(1136, 1216)]) (by decide)
  have wd : ∀ {o : Nat} {v : Sym} {y : Nat}, (0, o + 16, v) ∈ toNJ.words → y < 2 ^ 64 → inR [(1136, 1216)] o 8 = true → v.eval (oE st.data (a.call rt S m0) [.got "free"] [] [] (k + 3666)) = BitVec.ofNat 64 y → FW m0 s2.data o y := fun h hy ho e ↦ by
    have := W1.fw h e
    rw [← lf_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy] at this
    exact fwSame hf2 ho this
  have wa : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toNJ.words → inR [(1136, 1216)] o 8 = true → v.eval (oE st.data (a.call rt S m0) [.got "free"] [] [] (k + 3666)) = y → FW m0 s2.data o y.toNat := fun h ho e ↦ by
    have := W1.fw h e
    rw [← lf_eq] at this
    exact fwSame hf2 ho this
  have rg : ∀ r : Reg64, (Sym.reg r).eval (oE st.data (a.call rt S m0) [.got "free"] [] [] (k + 3666)) = reg st.data r := fun _ ↦ rfl
  refine cont s2 ⟨⟨_, A2⟩, (sv2 .r13 rfl).trans ((W1.regs (.r13, .reg .r13) (by simp [toNJ])).trans H.r13), H.sk.eff E (by decide) sub, H.early.eff E (by decide), fwSame hf (by decide) H.sums,
    ⟨wd (v := fL 11456) (by simp [toNJ]) (by decide) (by decide) (fe' (c := a.call rt S m0) H.evalW.1), wa (v := fL 11464) (by simp [toNJ]) (by decide) (fe (c := a.call rt S m0) H.evalW.2.1)⟩,
    ⟨wd (v := .lit 14400) (by simp [toNJ]) (by decide) (by decide) rfl, wa (v := .reg .r12) (by simp [toNJ]) (by decide) ((rg _).trans H.r12)⟩,
    ⟨wd (v := .lit 4800) (by simp [toNJ]) (by decide) (by decide) rfl, wa (v := .reg .r15) (by simp [toNJ]) (by decide) ((rg _).trans H.r15)⟩,
    ⟨⟨wd (v := fL 11472) (by simp [toNJ]) (by decide) (by decide) (fe' (c := a.call rt S m0) H.evalW.2.2), wd (v := .lit 14400) (by simp [toNJ]) (by decide) (by decide) rfl, wd (v := .lit 4800) (by simp [toNJ]) (by decide) (by decide) rfl⟩,
      wa (v := .ptr 0 1568) (by simp [toNJ]) (by decide) ((ev_ptr0 (c := a.call rt S m0) 1568).trans (lf_eq (a.call rt S m0) 1552).symm),
      elemsSame (E.blk (b := (B, 442368)) (by simp)) H.eval fun i hi ↦ inRange_at (by omega), ?_, ?_⟩, H.kappa.1.congr hf (by decide), fwSame hf (by decide) H.kappa.2⟩
  · exact (H.split.same (b := (V, 115200)) (E.blk (by simp)) (show 12800 * 9 ≤ 115200 by decide) (by decide)).words (by rw [show 8 * (1600 * 9) = 115200 by decide]; exact hnw (b := (V, 115200)) (by simp)) fun i hi t ht ↦ splitRow_at hi ht
  · exact (H.con.same (b := (C, 38400)) (E.blk (by simp)) (show 12800 * 3 ≤ 38400 by decide) (by decide)).words (by rw [show 8 * (1600 * 3) = 38400 by decide]; exact hnw (b := (C, 38400)) (by simp)) fun i hi t ht ↦ row_at hi ht

/-- **`Round::new`** (`3418` to `3666`), or a refused allocation. -/
theorem new_round (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) {Se : Nat} (hev : PolyEvalAt rt Se) (hSe : Fits (a.call rt S m0) (Se + 6752)) (hw : a.claim.weights.length = 1600)
    (hpc : st.pc = Host.addrOf (k + 3418)) (H : SkipCut rt S a d m0 lines P x sp pf pv σc st.data) (hlen : x.rs.length ≤ a.claim.point.length)
    (cont : ∀ st' B V C, RoundAt k rt S a d m0 lines P x sp pf pv B V C st' → Goes k s0 M st') : Goes k s0 M st :=
  new_start hp he L hpc H hlen fun _ _ _ H1 G1 ↦ NewAt.loop hp he hw (fun _ H2 ↦ H2.toEval hp he L hev hSe fun _ _ _ H3 G3 ↦ SpAt.loop hp he hw (fun _ H4 ↦ H4.toRound hp he L fun st' H5 ↦ cont st' _ _ _ H5) (Nat.zero_add _) (by decide) H3 G3)
    (Nat.zero_add _) (by decide) H1 G1

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.new_round
