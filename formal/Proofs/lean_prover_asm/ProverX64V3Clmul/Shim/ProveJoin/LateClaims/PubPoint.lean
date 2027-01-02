import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Claim
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.PubWalks
import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The point of the public input's claims

- `memset_step`: `memset(p, 0, n)` in a held block, at the cut that calls it.
- `pub_point`: 5976 to 6037, the point `(r, 0, …, 0)` in a new block, up to the call for its first copy.
- `clone_step`: from the call of `__rust_alloc` for a copy of the point to the return of `memcpy`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen got_seen own_live got_own own_nodup own_eq own_apart frOf inRange_lt' clear live_byte)
open LeanVM.Parameters

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 2000

/-- The ranges of the frame that the code writes from 5976 to 6204. -/
abbrev pubL : List (Nat × Nat) := [(112, 120), (144, 160), (192, 208), (480, 664), (1344, 1512)]

/-- The point `(r, 0, …, 0)` of `n` coordinates. -/
def pubPt (r : E) (n : Nat) : List E := r :: List.replicate (n - 1) 0

theorem pubPt_length {r : E} {n : Nat} (h : 0 < n) : (pubPt r n).length = n := by simp [pubPt]; omega

theorem rust_pub : (6000, some rustAllocL) ∈ lateCalls ∧ ∀ j < 3, (at3 j 6036 6089 6139, some rustAllocL) ∈ lateCalls := by decide +kernel
theorem lim_cpy : ∀ j < 3, BusTables.limOk 0 (eCpy j) = true := by decide +kernel
theorem sym_memset : "memset" ∈ runtimeSyms := by decide

/-- **The point's bytes**: `r` in the first three words, and zeros. -/
theorem pubPt_at {d : DataMem} {q : BitVec 64} {r : E} {n : Nat} (hn : 0 < n) (hw : NoWrap q (24 * n)) (h1 : BytesAt d q r.toBytes) (h2 : ∀ i, 24 ≤ i → i < 24 * n → d.get? (q + BitVec.ofNat 64 i) = some 0) : EsAt d q (pubPt r n) := by
  refine ⟨by rw [pubPt_length hn]; exact hw, fun i hi ↦ ?_⟩
  have hl : r.toBytes.length = 24 := NativeProver.Transcript.length_toBytes r
  have e0 : (0 : E).toBytes = List.replicate 24 0 := by decide +kernel
  have e : (pubPt r n).flatMap E.toBytes = r.toBytes ++ List.replicate (24 * (n - 1)) 0 := by
    unfold pubPt
    rw [List.flatMap_cons]
    congr 1
    generalize n - 1 = k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.flatMap_cons, ih, e0, ← List.replicate_add]; congr 1; omega
  have hi' : i < 24 + 24 * (n - 1) := by rw [e, List.length_append, hl, List.length_replicate] at hi; exact hi
  simp only [e]
  by_cases h : i < 24
  · rw [List.getElem_append_left (by omega)]
    exact h1 i (by omega)
  · rw [List.getElem_append_right (by omega), List.getElem_replicate]
    exact h2 i (by omega) (by omega)

/-- A scalar from its words. -/
theorem bytes_limbs {d : DataMem} {a : BitVec 64} {v : E} (h : ∀ j : Fin 3, ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 (8 * j.val)) 8 (ProverAsm.Bus.X64.ProductsInto.limbW v j).toNat) : BytesAt d a v.toBytes := fun i hi ↦ by
  have h24 : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
  have hj : i / 8 < 3 := by omega
  have g2 := (h ⟨i / 8, hj⟩).byte (i := i % 8) (by omega)
  have g3 := ProverAsm.Bus.X64.ProductsInto.E.toBytes_getElem? v hj (Nat.mod_lt i (by decide))
  rw [Nat.div_add_mod] at g3
  obtain ⟨hl, g4⟩ := List.getElem?_eq_some_iff.mp g3
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at g2
  refine g2.trans ?_
  rw [g4, Sym.byteOf, Nat.pow_mul]

section
variable [Host] {rt : Runtime} {S Sr Sf : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own ws : List (BitVec 64 × Nat)} {k n : Nat} {s0 st : MachineState} {R : MachineState → Prop} {d0 : DataMem} {To Ti pl q : BitVec 64} {r : E}

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0)
include H

/-- **`memset(p, 0, n)`** at the start of the held block `p`. -/
theorem memset_step (hset : MemsetSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! "memset") (hr : Reaches s0 st)
    {b : BitVec 64 × Nat} (hb : b ∈ own) {n : Nat} (h0 : 0 < n) (hn : n ≤ b.2) (hdi : reg st.data .rdi = b.1) (hsi : reg st.data .rsi = 0) (hdx : (reg st.data .rdx).toNat = n)
    (cont : ∀ st' : MachineState, KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data → BusTables.After m0 [] s0 st "memset" [] (own.filter (· ∉ [b])) st' → (∀ i < n, st'.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = some 0) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.wide
  obtain ⟨m1, w1, -, -, -, -⟩ := own_live h hb
  obtain ⟨wd, hd⟩ := inRange_part (o := 0) w1 (by omega) h0
  rw [BitVec.add_zero] at wd hd
  have offs : ∀ q, InRange b.1 n q → ¬ scratch st.data Sr q := fun q hq hx ↦ h.own_stk H hb (hd q hq) (H.stkR.mpr (by have := (h.callee_stk H (by omega)).mp hx; omega))
  refine pure_step H (L := []) (V := fun _ ↦ False) (kp := own.filter (· ∉ [b])) hset hSr h hpc (fun hp hc ↦ ?_) hr (X := InRange b.1 n) (fun c hc ↦ (List.mem_filter.mp hc).1) (fun m' ⟨⟨⟨d, hq, hs⟩, hk⟩, hdf⟩ ↦ ?_)
    (fun q hq ↦ .inr (.inr ⟨b, hb, by simp, hd q hq⟩)) fun st' ⟨⟨⟨d, hq, hs⟩, hk⟩, hdf⟩ hk' ha hsame ↦ cont st' hk' ha fun i hi ↦ ?_
  · have hstk : StackOk st.data Sr := hp.1
    refine ⟨?_, hstk, DataRule.of_inv hc hp.2.1 fun q hq ↦ ?_⟩
    · show StackOk st.data 0 ∧ Mapped _ _ _ ∧ NoWrap _ _ ∧ Apart _ _ _ _
      rw [hdi, hdx]
      refine ⟨(h.rtPre (Sr := 0) H (by omega) (by omega)).1, fun i hi ↦ m1 i (by omega), wd, ?_⟩
      have e : (rspOf st.data).toNat = (rspOf m0).toNat - 2944 := by rw [h.rsp, H.sub (by omega)]
      refine Fragment.apart_of_disjoint h0 (by omega) wd (by unfold NoWrap; omega) fun q hq hx ↦ h.own_stk H hb (hd q hq) (H.stkR.mpr ?_)
      have := (inRange_iff (show NoWrap (rspOf st.data) 8 by unfold NoWrap; omega)).mp hx
      omega
    · unfold CopyMem at hq
      rw [hdi, hdx] at hq
      rcases hq with hq | hq
      · exact (live_byte h.la (h.own.live b hb) (hd q hq)).2
      · exact hp.2.2.2.1 q hq
  · obtain ⟨-, -, h3, h4⟩ := hq
    refine ⟨⟨h4.1, hk⟩, fun q hq ↦ (hs q fun hx ↦ hq (.inl hx)).trans (h3 q fun hx ↦ hq (.inr ?_)), hdf⟩
    rwa [hdi, hdx] at hx
  · obtain ⟨-, h3, -, -⟩ := hq
    rw [hdi, hsi, hdx] at h3
    have := h3 i (by rw [List.length_replicate]; exact hi)
    rw [List.getElem_replicate] at this
    exact (hs _ fun hx ↦ offs _ (inRange_lt' hi) hx).trans this

/-- **The state while the three claims are made**: `q` the point's block, `own` with it the blocks that are held. -/
structure PubRegs (pl : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  rbp : reg m .rbp = BitVec.ofNat 64 n
  r12 : reg m .r12 = BitVec.ofNat 64 (24 * n)
  r14 : reg m .r14 = pl
  r15 : reg m .r15 = BitVec.ofNat 64 ncol

variable (hpl : Placed peCode k)
include hpl

/-- **A copy of the point**: from the call of `__rust_alloc` to the return of `memcpy`. -/
theorem clone_step (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti) {j : Nat} (hj : j < 3) {pt : List E} (hl : pt.length = n) (h0 : 0 < n) (hn : n < 2 ^ 32) (K : KeptAt rt S σ T pool wp tb cell sc (2936 + 8) blocks W m0 σ' lines' own st.data)
    (hpc : st.pc = Kraken.label! rustAllocL) (hret : retOf st.data = Host.addrOf (k + at3 j 6037 6090 6140)) (hre : Reaches s0 st) (r1 : PubRegs pl n st.data) (r2 : reg st.data .r13 = q) (r3 : reg st.data .rdi = BitVec.ofNat 64 (24 * n)) (r4 : reg st.data .rsi = 8)
    (hq : (q, 24 * n) ∈ own) (hp : EsAt st.data.dmem q pt) (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' p, st'.pc = Host.addrOf (k + at3 j 6044 6097 6147) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' ((p, 24 * n) :: own) st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem → Reaches s0 st' →
      PubRegs pl n st'.data → reg st'.data .r13 = q → reg st'.data .rbx = p → EsAt st'.data.dmem p pt → p ≠ 0 ∧ p.toNat % 8 = 0 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have tn : (BitVec.ofNat 64 (24 * n)).toNat = 24 * n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine rust_alloc_step H U.alloc U.deep K hpc (n := 24 * n) (by rw [r3, tn]) r4 (by omega) hre fun s2 σ2 own2 hown K2 A2 ↦ ?_
  have pc2 : s2.pc = Host.addrOf (k + at3 j 6037 6090 6140) := A2.pc.trans hret
  have walk : ∀ {s : MachineState}, Reaches s s2 → _ := fun {s} (hr : Reaches s s2) ↦ go H hpl (s0 := s) (R := R) K2 (okBuf j hj) [reg s2.data .rax, q, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl] 0 rfl rfl pc2 (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) hr
    ⟨(A2.regs .rbp rfl).trans r1.rbp, (A2.regs .r12 rfl).trans r1.r12, (A2.regs .r14 rfl).trans r1.r14, (A2.regs .r15 rfl).trans r1.r15, rfl, (A2.regs .r13 rfl).trans r2, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
  by_cases hz : reg s2.data .rax = 0
  · refine walk (.refl _) ⟨fun s3 G3 K3 ↦ ?_, fun s3 G3 K3 ↦ ?_, trivial⟩
    · refine .done _ (stop s3 (refused_rust (rust_pub.2 j hj) G3.pc.1 G3.regs.1 ?_))
      rw [show at3 j 6036 6089 6139 + 1 = at3 j 6037 6090 6140 by unfold at3; split_ifs <;> rfl, ← hret]
      exact A2.answered (· = 0) hz s3 G3.reach
    · exact absurd ((isZ_iff G3.conds.1).mpr hz) (by decide)
  refine walk A2.reach ⟨fun s3 G3 K3 ↦ absurd ((isZ_iff G3.conds.1).mp rfl) hz, fun s3 G3 K3 ↦ ?_, trivial⟩
  obtain ⟨-, h8, rfl⟩ := hown.resolve_left fun hx ↦ hz hx.1
  set p := reg s2.data .rax with hpd
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ : reg s3.data .rbp = BitVec.ofNat 64 n ∧ reg s3.data .r12 = BitVec.ofNat 64 (24 * n) ∧ reg s3.data .r14 = pl ∧ reg s3.data .r15 = BitVec.ofNat 64 ncol ∧ reg s3.data .rax = p ∧ reg s3.data .r13 = q ∧ True := G3.regs
  obtain ⟨hs, ha⟩ := got_only H K3 sym_memcpy
  have pc3 : s3.pc = Host.addrOf (k + at3 j 6039 6092 6142) := G3.pc
  refine go H hpl K3 (okCpy j hj) [p, q, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl, gotAddr "memcpy"] 0 (lim_cpy j hj) rfl pc3 hs ha (.inl rfl) G3.reach ⟨b1, b2, b3, b4, b5, b6, trivial⟩ ⟨LateClaims.got_word K3 sym_memcpy, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl
    ⟨fun s4 G4 K4 ↦ ?_, trivial⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, -⟩ : reg s4.data .rbp = BitVec.ofNat 64 n ∧ reg s4.data .r12 = BitVec.ofNat 64 (24 * n) ∧ reg s4.data .r14 = pl ∧ reg s4.data .r15 = BitVec.ofNat 64 ncol ∧ reg s4.data .rbx = p ∧ reg s4.data .r13 = q ∧ reg s4.data .rdi = p ∧
    reg s4.data .rsi = q ∧ reg s4.data .rdx = BitVec.ofNat 64 (24 * n) ∧ True := G4.regs
  have hnp := (List.nodup_cons.mp (own_nodup K2)).1
  have hqo : (q, 24 * n) ∈ (p, 24 * n) :: own := List.mem_cons_of_mem _ hq
  have f4 : FrSame m0 [] st.data.dmem s4.data.dmem := frSame_add (frSame_add A2.frame G3.frame (by rfl)) G4.frame (by rfl)
  have o4 : OwnSame own st.data.dmem s4.data.dmem := (A2.blocks.trans ((Got.held H K2 G3 rfl).sub fun _ h ↦ List.mem_cons_of_mem _ h)).trans ((Got.held H K3 G4 rfl).sub fun _ h ↦ List.mem_cons_of_mem _ h)
  refine copy_step H U.memcpy U.deep K4 G4.pc.1 G4.reach (b := (p, 24 * n)) (b' := (q, 24 * n)) List.mem_cons_self hqo (fun e ↦ hnp (e ▸ hq)) (o := 0) (n := 24 * n) (by omega) (by simp) le_rfl (c7.trans (BitVec.add_zero _).symm) c8 (by rw [c9, tn]) fun s5 K5 A5 hby _ ↦ ?_
  have hg := copied_get (own_live K4 hqo).1 hby
  refine cont s5 σ2 p (A5.pc.trans G4.pc.2) K5 (frSame_add f4 A5.frame rfl) (o4.trans (A5.blocks.sub fun c hc ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hc, by simpa using fun e : c = (p, 24 * n) ↦ hnp (e ▸ hc)⟩)) A5.reach
    ⟨(A5.regs .rbp rfl).trans c1, (A5.regs .r12 rfl).trans c2, (A5.regs .r14 rfl).trans c3, (A5.regs .r15 rfl).trans c4⟩ ((A5.regs .r13 rfl).trans c6) ((A5.regs .rbx rfl).trans c5) ?_ ⟨hz, h8⟩
  refine esAt_moved hp (by rw [hl]; exact (own_live K2 List.mem_cons_self).2.1) fun i hi ↦ ?_
  rw [hl] at hi
  have e4 := hg i hi
  rw [BitVec.add_zero] at e4
  exact e4.trans (o4 _ hq _ (inRange_lt' hi))

/-- **The point**: 5976 to the call for its first copy. -/
theorem pub_point (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti) (hset : MemsetSpec rt Sr) (h0 : 0 < n) (hn : n < 2 ^ 32) (h : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 pubL d0 5976 ws ws σ' st) {zp : Nat} (hz : 24 * ncol ≤ zp) (hpm : (pl, zp) ∈ ws)
    (w1 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 1984) 8 ncol) (w2 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 1976) 8 pl.toNat) (w3 : ProverAsm.Runtime.WordAt st.data.dmem pl 8 1) (w4 : ProverAsm.Runtime.WordAt st.data.dmem (pl + BitVec.ofNat 64 8) 8 n) (hr : BytesAt st.data.dmem (fr m0 928) r.toBytes)
    (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' q, st'.pc = Kraken.label! rustAllocL → retOf st'.data = Host.addrOf (k + 6037) → KeptAt rt S σ T pool wp tb cell sc 2944 blocks W m0 σ'' lines' ((q, 24 * n) :: ws) st'.data → FrSame m0 [(112, 120)] st.data.dmem st'.data.dmem → OwnSame ws st.data.dmem st'.data.dmem → Reaches s0 st' →
      PubRegs pl n st'.data → reg st'.data .r13 = q → reg st'.data .rdi = BitVec.ofNat 64 (24 * n) → reg st'.data .rsi = 8 → EsAt st'.data.dmem q (pubPt r n) → ProverAsm.Runtime.WordAt st'.data.dmem (fr m0 112) 8 n → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have K := h.kept
  have tn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have tn24 : (BitVec.ofNat 64 (24 * n)).toNat = 24 * n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hz : 5040 ≤ zp := hz
  have eb : ∀ {E : Env}, E.vars 20 = BitVec.ofNat 64 n → (by24 (.var 20)).eval E = BitVec.ofNat 64 (24 * n) := fun h ↦ by24_eval h
  refine go H hpl K okKap [pl, 0, BitVec.ofNat 64 n] 0 rfl rfl h.pc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; have e := (own_seen H K hpm).part (o := 0) (k := 24) (by simp only; omega) (by decide); rw [BitVec.add_zero] at e; exact e) (List.pairwise_singleton _ _) (.inl rfl) h.reach trivial
    ⟨w1, ?_, ?_, ?_, trivial⟩ rfl trivial trivial trivial ⟨trivial, rfl, trivial, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, trivial⟩
  · show ProverAsm.Runtime.WordAt _ _ 8 ((Sym.ptr 1 0).eval _).toNat
    rw [ptr0_eval]
    exact w2
  · show ProverAsm.Runtime.WordAt _ (pl + BitVec.ofNat 64 0) 8 1
    rw [BitVec.add_zero]
    exact w3
  · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 n).toNat
    rw [tn]
    exact w4
  · have := (isZ_iff G1.conds.1).mp rfl
    rw [eb rfl] at this
    have := congrArg BitVec.toNat this
    rw [tn24] at this
    exact absurd this (by show ¬ 24 * n = 0; omega)
  swap
  · have := (ule_nat (x := n) (y := 384307168202282325) G1.conds.1 rfl rfl (by omega) (by decide)).not.mp (by decide)
    omega
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := G1.regs
  replace a2 := a2.trans (eb rfl)
  replace a3 := a3.trans (ptr0_eval _ _)
  replace a5 := a5.trans (eb rfl)
  have f1 : FrSame m0 [] st.data.dmem s1.data.dmem := FrSame.mono G1.frame rfl
  have o1 : OwnSame ws st.data.dmem s1.data.dmem := Got.held H K G1 rfl
  refine rust_alloc_step H U.alloc U.deep K1 G1.pc.1 (n := 24 * n) (by rw [a5, tn24]) a6 (by omega) G1.reach fun s2 σ2 own2 hown K2 A2 ↦ ?_
  have walk : ∀ {s : MachineState}, Reaches s s2 → _ := fun {s} (hre : Reaches s s2) ↦ go H hpl (s0 := s) (R := R) K2 okKapN [reg s2.data .rax, 0, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl] 0 rfl rfl (A2.pc.trans G1.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) hre
    ⟨(A2.regs .rbp rfl).trans a1, (A2.regs .r12 rfl).trans a2, (A2.regs .r14 rfl).trans a3, (A2.regs .r15 rfl).trans a4, rfl, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, rfl, trivial⟩ rfl
  by_cases hzr : reg s2.data .rax = 0
  · refine walk (.refl _) ⟨fun s3 G3 K3 ↦ ?_, fun s3 G3 K3 ↦ ?_, trivial⟩
    · exact absurd ((isZ_iff (not_eval G3.conds.1)).mpr hzr) (by decide)
    · exact .done _ (stop s3 (refused_rust rust_pub.1 G3.pc.1 G3.regs.1 (G1.pc.2 ▸ A2.answered (· = 0) hzr s3 G3.reach)))
  refine walk A2.reach ⟨fun s3 G3 K3 ↦ ?_, fun s3 G3 K3 ↦ absurd ((isZ_iff (not_eval G3.conds.1)).mp rfl) hzr, trivial⟩
  obtain ⟨-, h8, rfl⟩ := hown.resolve_left fun hx ↦ hzr hx.1
  set q := reg s2.data .rax with hqd
  have hqm : (q, 24 * n) ∈ (q, 24 * n) :: ws := List.mem_cons_self
  have hnq := (List.nodup_cons.mp (own_nodup K2)).1
  obtain ⟨-, qw, -, -, -, qe⟩ := own_live K2 hqm
  have qe : q.toNat + 24 * n < 2 ^ 64 := qe
  have sub : ∀ c ∈ ws, c ∈ (q, 24 * n) :: ws := fun _ h ↦ List.mem_cons_of_mem _ h
  have filt : ∀ c ∈ ws, c ∈ ((q, 24 * n) :: ws).filter (· ∉ [(q, 24 * n)]) := fun c hc ↦ List.mem_filter.mpr ⟨sub c hc, by simpa using fun e : c = (q, 24 * n) ↦ hnq (e ▸ hc)⟩
  have f3 : FrSame m0 [(112, 120)] st.data.dmem s3.data.dmem := (frSame_add (frSame_add f1 A2.frame rfl) G3.frame (by rfl)).mono rfl
  have o3 : OwnSame ws st.data.dmem s3.data.dmem := (o1.trans A2.blocks).trans ((Got.held H K2 G3 rfl).sub sub)
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ : reg s3.data .rbp = BitVec.ofNat 64 n ∧ reg s3.data .r12 = BitVec.ofNat 64 (24 * n) ∧ reg s3.data .r14 = pl ∧ reg s3.data .r15 = BitVec.ofNat 64 ncol ∧ reg s3.data .rax = BitVec.ofNat 64 n ∧ reg s3.data .r13 = q ∧ True := G3.regs
  -- a region of the point's block
  have part : ∀ {o z : Nat}, o + z ≤ 24 * n → 0 < z → NoWrap (q + BitVec.ofNat 64 o) z ∧ (∀ x, InRange (q + BitVec.ofNat 64 o) z x → InRange q (24 * n) x) ∧ ∀ i < 24 * n, InRange (q + BitVec.ofNat 64 o) z (q + BitVec.ofNat 64 i) → o ≤ i ∧ i < o + z := fun {o z} ho hz ↦ by
    obtain ⟨w, hin⟩ := inRange_part (o := o) qw ho hz
    refine ⟨w, hin, fun i hi hx ↦ ?_⟩
    have w : NoWrap (q + BitVec.ofNat 64 o) z := w
    have := (inRange_iff w).mp hx
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  -- what follows once all but the last element are zero
  have rest : ∀ s4, s4.pc = Host.addrOf (k + 6026) → KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ2 lines' ((q, 24 * n) :: ws) s4.data → FrSame m0 [(112, 120)] st.data.dmem s4.data.dmem → OwnSame ws st.data.dmem s4.data.dmem → Reaches s0 s4 →
      PubRegs pl n s4.data → reg s4.data .rax = q + BitVec.ofNat 64 (24 * (n - 1)) → reg s4.data .r13 = q → (∀ i < 24 * (n - 1), s4.data.dmem.get? (q + BitVec.ofNat 64 i) = some 0) → ProverAsm.Runtime.WordAt s4.data.dmem (fr m0 112) 8 n → Eventually (step1 Host.exe) R s4 := by
    intro s4 pc4 K4 f4 o4 re4 r4 ra rq z4 w112
    obtain ⟨p1, p2, p3⟩ := part (o := 24 * (n - 1)) (z := 24) (by omega) (by decide)
    refine go H hpl K4 okLast [q + BitVec.ofNat 64 (24 * (n - 1)), q, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl] 24 rfl rfl pc4 (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (own_seen H K4 hqm).part (o := 24 * (n - 1)) (k := 24) (by simp only; omega) (by decide)) (List.pairwise_singleton _ _)
      (.inr ⟨_, rfl, le_rfl, fun x hx ↦ ⟨_, hqm, p2 x hx⟩⟩) re4 ⟨r4.rbp, r4.r12, r4.r14, r4.r15, reg_base ra rfl, rq, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun s5 G5 K5 ↦ ?_, trivial⟩
    obtain ⟨c1, c2, c3, c4, c5, -⟩ : reg s5.data .rbp = BitVec.ofNat 64 n ∧ reg s5.data .r12 = BitVec.ofNat 64 (24 * n) ∧ reg s5.data .r14 = pl ∧ reg s5.data .r15 = BitVec.ofNat 64 ncol ∧ reg s5.data .r13 = q ∧ True := G5.regs
    have off5 : ∀ x, ¬ scratchRet m0 S x → ¬ InRange (q + BitVec.ofNat 64 (24 * (n - 1))) 24 x → s5.data.dmem.get? x = s4.data.dmem.get? x := fun x hx hn ↦ G5.off x hx fun p hp h1 b n' hbn hin ↦ by
      simp only [List.map_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn)
      exact hn ((inRange_iff p1).mpr ⟨by have h5 := hin.1; rwa [Nat.add_zero] at h5, hin.2⟩)
    have o5 : OwnSame ws s4.data.dmem s5.data.dmem := fun x hx y hy ↦ off5 y (K4.own_stk H (sub x hx) hy) fun hz ↦ hnq (own_eq K4 (sub x hx) hqm hy (p2 y hz) ▸ hx)
    have z5 : ∀ i < 24 * n, s5.data.dmem.get? (q + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
      by_cases h1 : i < 24 * (n - 1)
      · exact (off5 _ (K4.own_stk H hqm (inRange_lt' hi)) fun hx ↦ by have := p3 i hi hx; omega).trans (z4 i h1)
      · obtain ⟨y0, y1, y2, -⟩ : ProverAsm.Runtime.WordAt s5.data.dmem (q + BitVec.ofNat 64 (24 * (n - 1)) + BitVec.ofNat 64 0) 8 0 ∧ ProverAsm.Runtime.WordAt s5.data.dmem (q + BitVec.ofNat 64 (24 * (n - 1)) + BitVec.ofNat 64 8) 8 0 ∧
          ProverAsm.Runtime.WordAt s5.data.dmem (q + BitVec.ofNat 64 (24 * (n - 1)) + BitVec.ofNat 64 16) 8 0 ∧ True := G5.words
        have key : ∀ o < 24, s5.data.dmem.get? (q + BitVec.ofNat 64 (24 * (n - 1)) + BitVec.ofNat 64 o) = some 0 := fun o ho ↦ by
          have b : ∀ {o' : Nat}, ProverAsm.Runtime.WordAt s5.data.dmem (q + BitVec.ofNat 64 (24 * (n - 1)) + BitVec.ofNat 64 o') 8 0 → ∀ i < 8, s5.data.dmem.get? (q + BitVec.ofNat 64 (24 * (n - 1)) + BitVec.ofNat 64 (o' + i)) = some 0 := fun hw i hi ↦ by
            have := hw.byte hi
            rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
            rw [this, Nat.zero_div]
            rfl
          obtain h1 | h1 | h1 : o < 8 ∨ 8 ≤ o ∧ o < 16 ∨ 16 ≤ o := by omega
          · have := b y0 o h1; rwa [Nat.zero_add] at this
          · have := b y1 (o - 8) (by omega); rwa [show 8 + (o - 8) = o by omega] at this
          · have := b y2 (o - 16) (by omega); rwa [show 16 + (o - 16) = o by omega] at this
        have := key (i - 24 * (n - 1)) (by omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (n - 1) + (i - 24 * (n - 1)) = i by omega] at this
    have f5 : FrSame m0 [(112, 120)] st.data.dmem s5.data.dmem := frSame_add f4 G5.frame rfl
    have rw5 := limb_words (fun i hi ↦ (f5.byte (o := 928) (n := 24) rfl (by decide) (by rwa [NativeProver.Transcript.length_toBytes] at hi)).trans (hr i hi) : BytesAt s5.data.dmem (fr m0 928) r.toBytes)
    obtain ⟨p1, p2, p3⟩ := part (o := 0) (z := 24) (by omega) (by decide)
    rw [BitVec.add_zero] at p1 p2 p3
    refine go H hpl K5 okFst [q, 0, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl, 0, 0, 0, 0, 0, 0, 0, ProverAsm.Bus.X64.ProductsInto.limbW r 0, ProverAsm.Bus.X64.ProductsInto.limbW r 1, ProverAsm.Bus.X64.ProductsInto.limbW r 2] 24 rfl rfl G5.pc
      (fun r hr ↦ by rw [List.mem_singleton.mp hr]; have e := (own_seen H K5 hqm).part (o := 0) (k := 24) (by simp only; omega) (by decide); rw [BitVec.add_zero] at e; exact e) (List.pairwise_singleton _ _) (.inr ⟨_, rfl, le_rfl, fun x hx ↦ ⟨_, hqm, p2 x hx⟩⟩) G5.reach
      ⟨c1, c2, c3, c4, reg_base c5 rfl, trivial⟩ ⟨by have := rw5 0; rw [← fr_add] at this; exact this, by have := rw5 1; rw [← fr_add] at this; exact this, by have := rw5 2; rw [← fr_add] at this; exact this, trivial⟩ rfl trivial trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s6 G6 K6 ↦ ?_, trivial⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, -⟩ := G6.regs
    have off6 : ∀ x, ¬ scratchRet m0 S x → ¬ InRange q 24 x → s6.data.dmem.get? x = s5.data.dmem.get? x := fun x hx hn ↦ G6.off x hx fun p hp h1 b n' hbn hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact absurd h1 (by decide)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn)
      exact hn ((inRange_iff p1).mpr ⟨by have h5 := hin.1; rwa [Nat.add_zero] at h5, hin.2⟩)
    have o6 : OwnSame ws s5.data.dmem s6.data.dmem := fun x hx y hy ↦ off6 y (K5.own_stk H (sub x hx) hy) fun hz ↦ hnq (own_eq K5 (sub x hx) hqm hy (p2 y hz) ▸ hx)
    have f6 : FrSame m0 [(112, 120)] st.data.dmem s6.data.dmem := frSame_add f5 G6.frame rfl
    obtain ⟨y0, y1, y2, -⟩ := G6.words
    refine cont s6 σ2 q G6.pc.1 G6.pc.2 K6 f6 ((o4.trans o5).trans o6) G6.reach ⟨d1, d2, d3, d4⟩ (d5.trans (ptr0_eval _ _)) d6 d7 (pubPt_at h0 qw (bytes_limbs fun j ↦ ?_) fun i hi hi' ↦ (off6 _ (K5.own_stk H hqm (inRange_lt' hi')) fun hx ↦ by have := p3 i hi' hx; omega).trans (z5 i hi')) ?_
    · match j with
      | 0 => exact y0
      | 1 => exact y1
      | 2 => exact y2
    · exact (frSame_add (L := []) (FrSame.mono G5.frame rfl) G6.frame (by rfl)).word rfl (by decide) w112
  -- the two ways there
  obtain ⟨hs, ha⟩ := got_only H K3 sym_memset
  refine go H hpl K3 okZeros [q, gotAddr "memset", BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl] 0 rfl rfl G3.pc hs ha (.inl rfl) G3.reach ⟨b1, b2, b3, b4, b5, b6, trivial⟩ ⟨LateClaims.got_word K3 sym_memset, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, trivial, rfl, trivial⟩ rfl
    ⟨fun s4 G4 K4 ↦ ?_, fun s4 G4 K4 ↦ ?_, fun s4 G4 K4 ↦ ?_, trivial⟩
  · have : BitVec.ofNat 64 n = 0 := (isZ_iff G4.conds.1).mp rfl
    rw [this] at tn
    exact absurd tn (by show ¬ 0 = n; omega)
  · have h1 := (ult_nat (x := n) (y := 2) G4.conds.1 rfl rfl (by omega) (by decide)).mp rfl
    obtain rfl : n = 1 := by omega
    obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := G4.regs
    exact rest s4 G4.pc K4 (frSame_add f3 G4.frame rfl) (o3.trans ((Got.held H K3 G4 rfl).sub sub)) G4.reach ⟨c1, c2, c3, c4⟩ (c5.trans (BitVec.add_zero _).symm) c6 (fun i hi ↦ absurd hi (Nat.not_lt_zero _)) G4.words.1
  · have h1 := (ult_nat (x := n) (y := 2) G4.conds.1 rfl rfl (by omega) (by decide)).not.mp (by decide)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, -⟩ := G4.regs
    have w112 : ProverAsm.Runtime.WordAt s4.data.dmem (fr m0 112) 8 (BitVec.ofNat 64 n).toNat := G4.words.1
    rw [tn] at w112
    have e8 : (reg s4.data .rdx).toNat = 24 * (n - 1) := by
      rw [c8, ad_nat (x := 24 * n) (y := 18446744073709551592) rfl rfl, BitVec.toNat_ofNat]
      omega
    refine memset_step H hset U.deep K4 G4.pc.1 G4.reach (b := (q, 24 * n)) hqm (n := 24 * (n - 1)) (by omega) (by simp only; omega) c6 c7 e8 fun s5 K5 A5 hz5 ↦ ?_
    refine go H hpl K5 okZeroed [q, 0, BitVec.ofNat 64 n, BitVec.ofNat 64 (24 * n), pl] 0 rfl rfl (A5.pc.trans G4.pc.2) (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) A5.reach
      ⟨(A5.regs .rbp rfl).trans c1, (A5.regs .r12 rfl).trans c2, (A5.regs .r14 rfl).trans c3, (A5.regs .r15 rfl).trans c4, (A5.regs .r13 rfl).trans c5, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun s6 G6 K6 ↦ ?_, trivial⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := G6.regs
    have o6 := Got.held H K5 G6 rfl
    refine rest s6 G6.pc K6 (frSame_add (frSame_add (frSame_add f3 G4.frame rfl) A5.frame rfl) G6.frame rfl) (((o3.trans ((Got.held H K3 G4 rfl).sub sub)).trans (A5.blocks.sub filt)).trans (o6.sub sub)) G6.reach ⟨d1, d2, d3, d4⟩ (d5.trans ?_) d6
      (fun i hi ↦ (o6 _ hqm _ (inRange_lt' (by simp only; omega))).trans (hz5 i hi)) ((frSame_add (L := []) A5.frame G6.frame (by rfl)).word rfl (by decide) w112)
    rw [ad_eval, ad_eval]
    show BitVec.ofNat 64 18446744073709551592 + (BitVec.ofNat 64 (24 * n) + q) = _
    rw [← BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

end

#guard_axioms memset_step
#guard_axioms clone_step
#guard_axioms pub_point

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
