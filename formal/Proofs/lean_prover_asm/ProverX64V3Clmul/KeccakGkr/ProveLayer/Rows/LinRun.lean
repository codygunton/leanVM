module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.ChiRun
import ProverAsm.Heavy

/-!
# The linear layer's transpose in `prove_layer` (x86-64)

From 9728 to 9845: the batch weights are put in the order before π and ρ (`lanes`), the column sums are made (`cols`), the next claim's weights are allocated and made (`nexts`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Rows (layerCode lf LayerArgs)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb limbN)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round hiding toF_add toF_toE
open ToRound ToSkip

set_option Elab.async false

@[expose] public section

/-- **What the end keeps of the frame** after the batch weights: the value's low limbs too. -/
structure LnK (c : LCall) (P : Ptrs3) (rw' T Q Eb : BitVec 64) (s y : E) (np nr : Nat) (cs : List E) (K : List Region) (d0 : DataMem) (m : MachineData) : Prop where
  hd : Hd c P rw' T Q s np nr cs K d0 m
  kw : Kw c P Q Eb s y np nr m
  y0 : FW c.m0 m 64 (toF y).c0.toNat
  y1 : FW c.m0 m 72 (toF y).c1.toNat

/-- **At the lanes' loop**, `L` lanes done. -/
structure LnAt [Host] (k : Nat) (c : LCall) (P : Ptrs3) (rw' T Q Eb C : BitVec 64) (s y : E) (np nr : Nat) (cs : List E) (K : List Region) (d0 : DataMem) (sp : Sponge) (pf : List UInt8) (w : Nat → E) (i L : Nat) (st : MachineState) : Prop where
  at_ : ∃ lines pv σ, AtL k c lines (bC C Eb T Q K) sp pf pv σ i st
  ln : LnK c P rw' T Q Eb s y np nr cs K d0 st.data
  bw : ElemsAt st.data.dmem C 1600 w
  rax : reg st.data .rax = addrOf piL
  rcx : reg st.data .rcx = addrOf rhoL
  rbx : reg st.data .rbx = C
  r14 : reg st.data .r14 = BitVec.ofNat 64 L
  r13 : reg st.data .r13 = c.l + BitVec.ofNat 64 (11472 + 1536 * L)
  gs : ElemsAt st.data.dmem (c.l + BitVec.ofNat 64 11472) (64 * L) (trF w)

/-- **At the column sums' loop**, `n` positions done. -/
structure CsAt [Host] (k : Nat) (c : LCall) (P : Ptrs3) (rw' T Q Eb C : BitVec 64) (s y : E) (np nr : Nat) (cs : List E) (K : List Region) (d0 : DataMem) (sp : Sponge) (pf : List UInt8) (g : Nat → E) (i n : Nat) (st : MachineState) : Prop where
  at_ : ∃ lines pv σ, AtL k c lines (bC C Eb T Q K) sp pf pv σ i st
  ln : LnK c P rw' T Q Eb s y np nr cs K d0 st.data
  rbx : reg st.data .rbx = C
  r12 : reg st.data .r12 = BitVec.ofNat 64 n
  rax : reg st.data .rax = BitVec.ofNat 64 (16 + 24 * n)
  rsi : reg st.data .rsi = BitVec.ofNat 64 14757395258967641293
  gs : ElemsAt st.data.dmem (c.l + BitVec.ofNat 64 11472) 1600 g
  cl : ElemsAt st.data.dmem (c.l + BitVec.ofNat 64 49872) 320 (clF g n)

/-- **At the last loop**, `n` of the next claim's weights made in the block `w1`. -/
structure LtAt [Host] (k : Nat) (c : LCall) (P : Ptrs3) (rw' T Q Eb C w1 : BitVec 64) (s y : E) (np nr : Nat) (cs : List E) (K : List Region) (d0 : DataMem) (sp : Sponge) (pf : List UInt8) (g h : Nat → E) (i n : Nat) (st : MachineState) : Prop where
  at_ : ∃ lines pv σ, AtL k c lines ((w1, 38400) :: bC C Eb T Q K) sp pf pv σ i st
  ln : LnK c P rw' T Q Eb s y np nr cs K d0 st.data
  rbx : reg st.data .rbx = C
  r14 : reg st.data .r14 = P.packW
  r12 : reg st.data .r12 = w1
  rax : reg st.data .rax = BitVec.ofNat 64 (16 + 24 * n)
  rdi : reg st.data .rdi = BitVec.ofNat 64 n
  rcx : reg st.data .rcx = 6144#64
  v1 : L2 st.data .mm1 (toF y).c0 (toF y).c1
  gs : ElemsAt st.data.dmem (c.l + BitVec.ofNat 64 11472) 1600 g
  cl : ElemsAt st.data.dmem (c.l + BitVec.ofNat 64 49872) 320 h
  out : ElemsAt st.data.dmem w1 n (ltF g h)

end

public section

section
variable [Host] {c : LCall} {P : Ptrs3} {rw' T Q Eb : BitVec 64} {s y : E} {np nr : Nat} {cs : List E} {K K' : List Region} {d0 : DataMem} {m m' : MachineData} {W : List (Nat × Nat)}

theorem LnK.eff (H : LnK c P rw' T Q Eb s y np nr cs K d0 m) (E1 : Eff c K' W m.dmem m'.dmem) (hW : (offR twR W && offR kwR W && offR [(64, 80)] W) = true) (hb : ∀ b ∈ bE T Q K, b ∈ K') : LnK c P rw' T Q Eb s y np nr cs K d0 m' := by
  simp only [Bool.and_eq_true] at hW
  have h := E1.fr hW.2
  exact ⟨H.hd.eff E1 hW.1.1 (hb _ (by simp)) fun b h ↦ hb b (by simp [h]), H.kw.eff E1 hW.1.2, fwSame h (by decide) H.y0, fwSame h (by decide) H.y1⟩

/-- Elements of the frame that a stretch does not write. -/
theorem fr_els {d d' : DataMem} (E1 : Eff c K' W d d') {o n : Nat} {f : Nat → E} (h : ElemsAt d (c.l + BitVec.ofNat 64 o) n f) (ho : ∀ j, o ≤ j → j < o + 24 * n → OffR W j) (hle : o + 24 * n ≤ 74480) : ElemsAt d' (c.l + BitVec.ofNat 64 o) n f := fun i hi ↦
  Rows.ElemAt.congr (h i hi) fun t ht ↦ by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact E1 _ (.inl ⟨_, by omega, ho _ (by omega) (by omega), rfl⟩)

/-- Limb `t` of an element of the frame, as a walk reads it. -/
theorem fr_ld {o i : Nat} {n : Nat} {f : Nat → E} (h : ElemsAt m.dmem (c.l + BitVec.ofNat 64 o) n f) (hi : i < n) {t : Nat} (ht : t < 3) {fx : List Fx} {w r : List Region} {ret : BitVec 64} :
    (Sym.load 0 (o + 24 * i + 8 * t) 8).eval (sE m c fx w r ret) = limb (toF (f i)) t := by
  have := elem_limb (h i hi) ht
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc] at this
  exact ev_load0 this

omit [Host] in
/-- An element of the frame by its three words. -/
theorem fr_el {o i : Nat} {d : DataMem} {z : E} (h : ∀ t < 3, WordAt d (c.l + BitVec.ofNat 64 (o + 24 * i + 8 * t)) 8 (limb (toF z) t).toNat) : ElemAt d (c.l + BitVec.ofNat 64 o + BitVec.ofNat 64 (24 * i)) z := by
  have e : ∀ t, c.l + BitVec.ofNat 64 (o + 24 * i + 8 * t) = c.l + BitVec.ofNat 64 o + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * t) := fun t ↦ by rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  have h0 := h 0 (by decide)
  rw [e, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
  exact elem_words.mpr ⟨h0, e 1 ▸ h 1 (by decide), e 2 ▸ h 2 (by decide)⟩

/-- **One element of the frame written.** -/
theorem fr_put {d d' : DataMem} {o n i : Nat} (E1 : Eff c K' [(0, 16), (o + 24 * i, o + 24 * i + 24)] d d') {f : Nat → E} {z : E} (h : ElemsAt d (c.l + BitVec.ofNat 64 o) n f) (ho : 16 ≤ o) (hle : o + 24 * n ≤ 74480)
    (hw : ∀ t < 3, WordAt d' (c.l + BitVec.ofNat 64 (o + 24 * i + 8 * t)) 8 (limb (toF z) t).toNat) : ElemsAt d' (c.l + BitVec.ofNat 64 o) n (upd f i z) := fun j hj ↦ by
  by_cases hij : j = i
  · subst hij; rw [upd_at]; exact fr_el hw
  rw [upd_ne f z hij]
  refine Rows.ElemAt.congr (h j hj) fun t ht ↦ ?_
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  refine E1 _ (.inl ⟨_, by omega, fun ab hab hin ↦ ?_, rfl⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
  rcases hab with rfl | rfl
  · have : o + (24 * j + t) < 16 := hin.2
    omega
  · have h1 : o + 24 * i ≤ o + (24 * j + t) := hin.1
    have h2 : o + (24 * j + t) < o + 24 * i + 24 := hin.2
    omega

omit [Host] in
theorem subW2 {a b c d : Nat} (h1 : c ≤ a) (h2 : b ≤ d) : subW [(0, 16), (a, b)] [(0, 16), (c, d)] = true := by simp [subW, h1, h2]

/-- The walk's literal for a counter. -/
theorem ptr0_ev {o : Nat} {fx : List Fx} {w r : List Region} {ret : BitVec 64} : (Sym.ptr 0 (.ofNat o)).eval (sE m c fx w r ret) = c.l + BitVec.ofNat 64 o := ev_ptr0 o

end

theorem pi_mem : (piL, ProverAsm.Statement.Keccak.piBytes) ∈ proveImageAll.tables ∧ (rhoL, ProverAsm.Statement.Keccak.rhoBytes) ∈ proveImageAll.tables := by decide +kernel
theorem pi_len : ProverAsm.Statement.Keccak.piBytes.length = 200 ∧ ProverAsm.Statement.Keccak.rhoBytes.length = 100 := by decide +kernel
theorem pi_bytes : ∀ L < 25, (∀ i < 8, ProverAsm.Statement.Keccak.piBytes[8 * L + i]? = some (Sym.byteOf (BitVec.ofNat 64 (keccakPi L)) i)) ∧
    ∀ i < 4, ProverAsm.Statement.Keccak.rhoBytes[4 * L + i]? = some (Sym.byteOf (BitVec.ofNat 64 (keccakRho.getD L 0)) i) := by decide +kernel

/-- The entry of the batch weights that `trF` reads. -/
theorem srcL_eq {L z : Nat} (hz : z < 64) (w : Nat → E) : trF w (64 * L + z) = w (srcL L z) := by
  unfold trF srcL
  rw [show (64 * L + z) / 64 = L by omega, show (64 * L + z) % 64 = z by omega]

theorem srcL_lt {L : Nat} (hL : L < 25) (z : Nat) : srcL L z < 1600 := by
  have h : keccakPi L < 25 := by unfold keccakPi; omega
  unfold srcL
  omega

section
variable [Host] {k : Nat} {c : LCall} {P : Ptrs3} {rw' T Q Eb C : BitVec 64} {s y b : LeanVM.Parameters.E} {np nr : Nat} {cs : List LeanVM.Parameters.E} {K : List Region} {d0 : DataMem} {st s0 : MachineState} {M : MachineState → Prop}
  {sp : Sponge} {pf : List UInt8} {w g h : Nat → LeanVM.Parameters.E} {S' : Nat}

omit [Host] in
theorem toOk_at {f w j : Nat} {T : To} (h1 : T.hp.all (fun x ↦ decide (f < x.1) && decide (x.1 ≤ f + w)) = true) {i : Nat} (h2 : T.stop = .at i) : ([T].all (toOk f w j)) = true := by
  simp [toOk, h1, h2, okStop, Round.retOk]

/-- **A lane.** -/
theorem LnAt.turn (hp : Placed code k) (he : LEntry c) {L : Nat} (hL : L < 25) (H : LnAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf w 9736 L st)
    (cont : ∀ st', LnAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf w (if L = 24 then 9769 else 9736) (L + 1) st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨lines, pv, σ, A⟩ := H.at_
  have hCm : (C, 38400) ∈ bC C Eb T Q K := List.mem_cons_self ..
  have hfx : ([.tbl piL 200, .tbl rhoL 100] : List Fx).all Fx.okB = true := by decide +kernel
  have hw := ranOk_get (List.all_eq_true.mp lnRun L (List.mem_range.mpr hL))
  have tb1 := (A.run.table he pi_mem.1).1
  have tb2 := (A.run.table he pi_mem.2).1
  have gb : ∀ {bs : List UInt8} {a : BitVec 64}, BytesAt st.data.dmem a bs → ∀ {i : Nat} {v : UInt8}, bs[i]? = some v → st.data.dmem.get? (a + BitVec.ofNat 64 i) = some v := fun {bs a} h i {v} hv ↦ by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    exact h i hi
  have hz : BitVec.ofInt 64 0 = 0#64 := rfl
  have hz' : BitVec.ofNat 64 0 = 0#64 := rfl
  refine walkO hp he A 0 (fx := [.tbl piL 200, .tbl rhoL 100]) [] [⟨(C, 38400), 0, 38400⟩] (nw := 0) hw (by rw [Bool.and_eq_true]; exact ⟨hfx, toOk_at (by simp [toLn]) rfl⟩) rfl (fun _ h ↦ absurd h List.not_mem_nil)
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl hCm, (show 0 < 38400 by decide), (show 0 + 38400 ≤ 38400 by decide)⟩) .nil (fun _ h ↦ absurd h List.not_mem_nil)
    ⟨H.rax.trans (BitVec.add_zero _).symm, H.rcx.trans (BitVec.add_zero _).symm, ?_, H.r14, H.r13.trans ptr0_ev.symm, trivial⟩ trivial trivial ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, trivial⟩ trivial fun F hF s1 W1 b1 E1 ↦ ?_
  · refine H.rbx.trans ?_
    show C = (C + BitVec.ofNat 64 0) + BitVec.ofInt 64 0
    rw [hz, hz', BitVec.add_zero, BitVec.add_zero]
  · exact gb tb1 ((pi_bytes L hL).1 i hi)
  · exact gb tb2 ((pi_bytes L hL).2 i hi)
  obtain rfl := List.mem_singleton.mp hF
  have E1 := E1 (bC C Eb T Q K) fun b hb ↦ ⟨.inl hb, fun _ h ↦ absurd h List.not_mem_nil⟩
  have E1' : Eff c (bC C Eb T Q K) [(0, 16), (11472, 49872)] st.data.dmem s1.data.dmem := E1.mono (fun _ h ↦ h) (subW2 (by omega) (by omega))
  have g1 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ (toLn L).regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  refine cont s1 ⟨⟨_, _, _, b1, W1.stop⟩, H.ln.eff E1' (by decide) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), els_eff H.bw E1' (sz := 38400) hCm (by decide), (g1 (v := .ptr 1 0) (by simp [toLn])).trans (BitVec.add_zero _),
    (g1 (v := .ptr 2 0) (by simp [toLn])).trans (BitVec.add_zero _), (g1 (v := .ptr 3 0) (by simp [toLn])).trans ?_, g1 (v := .lit (L + 1)) (by simp [toLn]), (g1 (v := .ptr 0 (.ofNat (11472 + 1536 * (L + 1)))) (by simp [toLn])).trans ptr0_ev, fun i hi ↦ ?_⟩
  · show (C + BitVec.ofNat 64 0) + BitVec.ofInt 64 0 = C
    rw [hz, hz', BitVec.add_zero, BitVec.add_zero]
  by_cases h1 : i < 64 * L
  · refine fr_els (n := 64 * L) E1 H.gs (fun j h2 h3 ab hab hin ↦ ?_) (by omega) i h1
    simp only [toLn, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl
    · have : j < 16 := hin.2
      omega
    · have : 11472 + 1536 * L ≤ j := hin.1
      omega
  obtain ⟨z, hz, rfl⟩ : ∃ z < 64, i = 64 * L + z := ⟨i - 64 * L, by omega, by omega⟩
  show ElemAt _ _ (trF w (64 * L + z))
  rw [srcL_eq hz]
  refine fr_el fun t ht ↦ ?_
  have := W1.fw (o := 11472 + 1536 * L + 24 * z + 8 * t) (v := .load 3 (24 * srcL L z + 8 * t) 8) (List.mem_flatMap.mpr ⟨z, List.mem_range.mpr hz, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩)
    (x := limb (toF (w (srcL L z))) t) (ld_eval (i := 3) (b := (C + BitVec.ofNat 64 0, 38400)) rfl (by
      have := elem_limb (H.bw _ (srcL_lt hL z)) ht
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
      rw [hz', BitVec.add_zero]
      exact this))
  rwa [show 11472 + 24 * (64 * L + z) + 8 * t = 11472 + 1536 * L + 24 * z + 8 * t by omega]

/-- **The batch weights in the order before π and ρ** (9728 to 9769). -/
theorem lanes (hp : Placed code k) (he : LEntry c) (hms : MemsetSpec c.rt S') (hS : Fits c S') {b : LeanVM.Parameters.E} (H : ChAt k c P rw' T Q Eb C s y b np nr cs K d0 sp pf 9728 1600 st)
    (cont : ∀ st', LnAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf (chF (eqTable cs) b 1600) 9769 25 st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨lines, pv, σ, A⟩ := H.at_
  refine walk0 hp he A 9734 (fx := [.got "memset"]) m1Run (by decide) fun F hF s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have C1 := W1.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E1 := E1 (bC C Eb T Q K) fun _ h ↦ .inl h
  have g1 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toM1.regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  have wd : ∀ {o : Nat} {v : Sym}, (0, o + 16, v) ∈ toM1.words → ∀ {z : BitVec 64}, v.eval (oE st.data c [.got "memset"] [] [] (k + 9734)) = z → FW c.m0 s1.data o z.toNat := fun h _ e ↦ by
    have := W1.fw h e
    rwa [← lf_eq] at this
  have sb : ∀ b ∈ bE T Q K, b ∈ bC C Eb T Q K := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have l1 : LnK c P rw' T Q Eb s y np nr cs K d0 s1.data := ⟨H.hd.eff E1 (by decide) (sb _ (by simp)) fun b h ↦ sb b (by simp [h]), H.kw.eff E1 (by decide), wd (o := 64) (v := .vreg .mm13 0) (by simp [toM1]) H.v13.1, wd (o := 72) (v := .vreg .mm13 1) (by simp [toM1]) H.v13.2⟩
  have r13 : reg s1.data .r13 = c.l + BitVec.ofNat 64 11472 := (g1 (v := .reg .r13) (by simp [toM1, ProveLayer.same])).trans H.r13
  refine memsetG hms hS he C1 (o := 11472) (n := 38400) ((g1 (v := .reg .r13) (by simp [toM1])).trans H.r13) (g1 (v := .lit 0) (by simp [toM1])) (by rw [show reg s1.data .rdx = _ from g1 (v := .lit 38400) (by simp [toM1])]; rfl) (by decide) (by decide) (by decide)
    fun s2 A2 sv2 E2 _ ↦ ?_
  have E2 := E2 (bC C Eb T Q K) fun _ h ↦ .inl h
  refine walk0 hp he A2 0 (fx := []) lhRun (by decide) fun F hF s3 W3 b3 E3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have E3 := E3 (bC C Eb T Q K) fun _ h ↦ .inl h
  have g3 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toLh.regs → reg s3.data r = v.eval _ := fun h ↦ W3.regs _ h
  have hC := List.mem_cons_self (a := (C, 38400)) (l := (Eb, 49152) :: bE T Q K)
  have h0 : LnAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf (chF (eqTable cs) b 1600) 9736 0 s3 := ⟨⟨_, _, _, b3, W3.stop⟩, (l1.eff E2 (by decide) sb).eff E3 (by decide) sb,
    els_eff (els_eff (els_eff H.w E1 (sz := 38400) hC (by decide)) E2 (sz := 38400) hC (by decide)) E3 (sz := 38400) hC (by decide), g3 (v := .label piL) (by simp [toLh]), g3 (v := .label rhoL) (by simp [toLh]),
    (g3 (v := .reg .rbx) (by simp [toLh, ProveLayer.same])).trans ((sv2 .rbx rfl).trans ((g1 (v := .reg .rbx) (by simp [toM1, ProveLayer.same])).trans H.rbx)), (g3 (v := .reg .r14) (by simp [toLh, ProveLayer.same])).trans ((sv2 .r14 rfl).trans (g1 (v := .lit 0) (by simp [toM1]))),
    (g3 (v := .reg .r13) (by simp [toLh, ProveLayer.same])).trans ((sv2 .r13 rfl).trans r13), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  have loop : ∀ {n L : Nat} {st : MachineState}, L + n = 25 → 0 < n → LnAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf (chF (eqTable cs) b 1600) 9736 L st → Goes k s0 M st := by
    intro n
    induction n with
    | zero => exact fun _ h ↦ absurd h (Nat.lt_irrefl 0)
    | succ n ih =>
      intro L st hn _ H
      refine H.turn hp he (by omega) fun st' H' ↦ ?_
      by_cases e : L = 24
      · subst e; exact cont st' H'
      · rw [ite_eq_right e] at H'; exact ih (by omega) (by omega) H'
  exact loop (n := 25) rfl (by decide) h0

/-- **A position of the column sums.** -/
theorem CsAt.turn (hp : Placed code k) (he : LEntry c) {n : Nat} (hn : n < 1600) (H : CsAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf g 9776 n st)
    (cont : ∀ st', CsAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf g (if n = 1599 then 9792 else 9776) (n + 1) st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨lines, pv, σ, A⟩ := H.at_
  have hw := ranOk_get (List.all_eq_true.mp csRun n (List.mem_range.mpr hn))
  have hc : colN n < 320 := by unfold colN; omega
  refine walkO hp he A 0 (fx := []) [] [] (nw := 0) hw (by rw [Bool.and_eq_true]; exact ⟨rfl, toOk_at (by simp [toCs]) rfl⟩) rfl (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil)
    ⟨H.r12, H.rax, H.rsi, trivial⟩ trivial trivial trivial trivial fun F hF s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have E1 := E1 (bC C Eb T Q K) fun b hb ↦ ⟨.inl hb, fun _ h ↦ absurd h List.not_mem_nil⟩
  have E1' : Eff c (bC C Eb T Q K) [(0, 16), (49872, 57552)] st.data.dmem s1.data.dmem := E1.mono (fun _ h ↦ h) (subW2 (by omega) (by omega))
  have g1 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ (toCs n).regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  refine cont s1 ⟨⟨_, _, _, b1, W1.stop⟩, H.ln.eff E1' (by decide) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), (g1 (v := .reg .rbx) (by simp [toCs, ProveLayer.same])).trans H.rbx, g1 (v := .lit (n + 1)) (by simp [toCs]),
    g1 (v := .lit (16 + 24 * (n + 1))) (by simp [toCs]), g1 (v := .lit 14757395258967641293) (by simp [toCs]), fr_els E1' H.gs (fun j h2 h3 ab hab hin ↦ ?_) (by decide), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl
    · have : j < 16 := hin.2
      omega
    · have : 49872 ≤ j := hin.1
      omega
  rw [clF_succ]
  refine fr_put E1 H.cl (by decide) (by decide) fun t ht ↦ W1.fw (v := xw (.load 0 (49872 + 24 * colN n + 8 * t) 8) (.load 0 (11472 + 24 * n + 8 * t) 8)) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩) ?_
  rw [ToRound.ev_xor, fr_ld H.cl hc ht, fr_ld H.gs hn ht, toF_xor]
  rfl

/-- **The column sums** (9769 to 9792). -/
theorem cols (hp : Placed code k) (he : LEntry c) (hms : MemsetSpec c.rt S') (hS : Fits c S') (H : LnAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf w 9769 25 st)
    (cont : ∀ st', CsAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf (trF w) 9792 1600 st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨lines, pv, σ, A⟩ := H.at_
  refine walk0 hp he A 9774 (fx := [.got "memset"]) m2Run (by decide) fun F hF s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have C1 := W1.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E1 := E1 (bC C Eb T Q K) fun _ h ↦ .inl h
  have g1 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toM2.regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  have sb : ∀ b ∈ bE T Q K, b ∈ bC C Eb T Q K := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  refine memsetG hms hS he C1 (o := 49872) (n := 7680) ((g1 (v := .ptr 0 49872) (by simp [toM2])).trans (ptr0_ev (o := 49872))) (g1 (v := .lit 0) (by simp [toM2])) (by rw [show reg s1.data .rdx = _ from g1 (v := .lit 7680) (by simp [toM2])]; rfl) (by decide) (by decide) (by decide)
    fun s2 A2 sv2 E2 hz ↦ ?_
  have E2 := E2 (bC C Eb T Q K) fun _ h ↦ .inl h
  refine walk0 hp he A2 0 (fx := []) shRun (by decide) fun F hF s3 W3 b3 E3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have E3 := E3 (bC C Eb T Q K) fun _ h ↦ .inl h
  have g3 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toSh.regs → reg s3.data r = v.eval _ := fun h ↦ W3.regs _ h
  have o1 : ∀ j, 11472 ≤ j → j < 11472 + 24 * 1600 → OffR ((0, 16) :: [(49872, 49872 + 7680)]) j := fun j h1 h2 ab hab hin ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl
    · have : j < 16 := hin.2
      omega
    · have : 49872 ≤ j := hin.1
      omega
  have o0 : ∀ {a j : Nat}, 16 ≤ a → a ≤ j → OffR [(0, 16)] j := fun {a j} h1 h2 ab hab hin ↦ by
    obtain rfl := List.mem_singleton.mp hab
    have : j < 16 := hin.2
    omega
  have h0 : CsAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf (trF w) 9776 0 s3 := ⟨⟨_, _, _, b3, W3.stop⟩, ((H.ln.eff E1 (by decide) sb).eff E2 (by decide) sb).eff E3 (by decide) sb,
    (g3 (v := .reg .rbx) (by simp [toSh, ProveLayer.same])).trans ((sv2 .rbx rfl).trans ((g1 (v := .reg .rbx) (by simp [toM2, ProveLayer.same])).trans H.rbx)), (g3 (v := .reg .r12) (by simp [toSh, ProveLayer.same])).trans ((sv2 .r12 rfl).trans (g1 (v := .lit 0) (by simp [toM2]))),
    g3 (v := .lit 16) (by simp [toSh]), g3 (v := .lit 14757395258967641293) (by simp [toSh]), fr_els E3 (fr_els E2 (fr_els E1 H.gs (fun j h _ ↦ o0 (by decide) h) (by decide)) o1 (by decide)) (fun j h _ ↦ o0 (by decide) h) (by decide),
    fr_els E3 (els_zero (fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hz i hi) fun i _ ↦ clF_zero _ i) (fun j h _ ↦ o0 (by decide) h) (by decide)⟩
  have loop : ∀ {m n : Nat} {st : MachineState}, n + m = 1600 → 0 < m → CsAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf (trF w) 9776 n st → Goes k s0 M st := by
    intro m
    induction m with
    | zero => exact fun _ h ↦ absurd h (Nat.lt_irrefl 0)
    | succ m ih =>
      intro n st hn _ H
      refine H.turn hp he (by omega) fun st' H' ↦ ?_
      by_cases e : n = 1599
      · subst e; exact cont st' H'
      · rw [ite_eq_right e] at H'; exact ih (by omega) (by omega) H'
  exact loop (m := 1600) rfl (by decide) h0

/-- **A position of the next claim's weights.** -/
theorem LtAt.turn (hp : Placed code k) (he : LEntry c) {w1 : BitVec 64} {n : Nat} (hn : n < 1600) (H : LtAt k c P rw' T Q Eb C w1 s y np nr cs K d0 sp pf g h 9802 n st)
    (cont : ∀ st', LtAt k c P rw' T Q Eb C w1 s y np nr cs K d0 sp pf g h (if n = 1599 then 9845 else 9802) (n + 1) st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨lines, pv, σ, A⟩ := H.at_
  have hw := ranOk_get (List.all_eq_true.mp ltRun n (List.mem_range.mpr hn))
  have hWm : (w1, 38400) ∈ (w1, 38400) :: bC C Eb T Q K := List.mem_cons_self ..
  have hne : ∀ {b : Region}, b ∈ bC C Eb T Q K → (w1, 38400) ≠ b := fun hb ↦ ne_bl A.run (l := []) rfl hb
  have hN : NoWrap w1 38400 := KeptB.ok he A.run (b := (w1, 38400)) (.inl hWm)
  have c1 : c1N n < 320 := by unfold c1N; omega
  have c2 : c2N n < 320 := by unfold c2N; omega
  refine walkO hp he A 0 (fx := []) [⟨(w1, 38400), 0, 38400⟩] [] (nw := 1) hw (by rw [Bool.and_eq_true]; exact ⟨rfl, toOk_at (by simp [toLt]) rfl⟩) rfl
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl hWm, (show 0 < 38400 by decide), (show 0 + 38400 ≤ 38400 by decide)⟩) (fun _ h ↦ absurd h List.not_mem_nil) (List.pairwise_singleton _ _) (fun _ _ _ h ↦ absurd h List.not_mem_nil)
    ⟨?_, H.rax, H.rdi, H.rcx, trivial⟩ trivial trivial trivial trivial fun F hF s1 W1 b1 E1 ↦ ?_
  · refine H.r12.trans ?_
    show w1 = (w1 + BitVec.ofNat 64 0) + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
  obtain rfl := List.mem_singleton.mp hF
  have E1 := E1 (bC C Eb T Q K) fun b hb ↦ ⟨.inl (List.mem_cons_of_mem _ hb), fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact hne hb⟩
  have E1' : Eff c (bC C Eb T Q K) [(0, 16)] st.data.dmem s1.data.dmem := E1
  have g1 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ (toLt n).regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  obtain ⟨S1, hm1, hmo⟩ := W1.raw
  have o0 : ∀ {a j : Nat}, 16 ≤ a → a ≤ j → OffR [(0, 16)] j := fun {a j} h1 h2 ab hab hin ↦ by
    obtain rfl := List.mem_singleton.mp hab
    have : j < 16 := hin.2
    omega
  have hb1 : (oE st.data c [] [⟨(w1, 38400), 0, 38400⟩] [] (k + 0)).base 1 = w1 := BitVec.add_zero _
  refine cont s1 ⟨⟨_, _, _, b1, W1.stop⟩, H.ln.eff E1' (by decide) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h), (g1 (v := .reg .rbx) (by simp [toLt, ProveLayer.same])).trans H.rbx, (g1 (v := .reg .r14) (by simp [toLt, ProveLayer.same])).trans H.r14,
    (g1 (v := .ptr 1 0) (by simp [toLt])).trans ?_, g1 (v := .lit (16 + 24 * (n + 1))) (by simp [toLt]), g1 (v := .lit (n + 1)) (by simp [toLt]), g1 (v := .lit 6144) (by simp [toLt]), ownV_get hmo hm1 (fun _ _ ↦ rfl) H.v1,
    fr_els E1' H.gs (fun j h _ ↦ o0 (by decide) h) (by decide), fr_els E1' H.cl (fun j h _ ↦ o0 (by decide) h) (by decide), fun i hi ↦ ?_⟩
  · exact (congrArg (· + BitVec.ofInt 64 0) hb1).trans (BitVec.add_zero _)
  by_cases h1 : i < n
  · refine Rows.ElemAt.congr (H.out i h1) fun t ht ↦ W1.byte (A.run.blk_keep he hWm ?_) fun x hx b' n' hb' j' hj' e ↦ ?_
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_of_lt _ (show 24 * i + t < 38400 by omega)
    obtain rfl := List.mem_singleton.mp hx
    have hb' : some (w1 + BitVec.ofNat 64 0, 38400) = some (b', n') := hb'
    cases hb'
    rw [show w1 + BitVec.ofNat 64 0 = w1 from BitVec.add_zero _, BitVec.add_assoc, ← BitVec.ofNat_add] at e
    have e1 := congrArg BitVec.toNat e
    unfold NoWrap at hN
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at e1
    intro ab hab hin
    obtain rfl := List.mem_singleton.mp hab
    have h2 : 24 * n ≤ j' := hin.1
    omega
  obtain rfl : i = n := by omega
  have wd : ∀ t < 3, WordAt s1.data.dmem (w1 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * t)) 8 (limb (toF (ltF g h i)) t).toNat := fun t ht ↦ by
    have := W1.words (1, 24 * i + 8 * t, xw (xw (.load 0 (49872 + 24 * c1N i + 8 * t) 8) (.load 0 (11472 + 24 * i + 8 * t) 8)) (.load 0 (49872 + 24 * c2N i + 8 * t) 8)) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
    rw [hb1, ToRound.ev_xor, ToRound.ev_xor, fr_ld H.cl c1 ht, fr_ld H.gs hn ht, fr_ld H.cl c2 ht, BitVec.xor_comm (limb (toF (h (c1N i))) t)] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold ltF
    rw [toF_xor, toF_xor]
    exact this
  have h0 := wd 0 (by decide)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
  exact elem_words.mpr ⟨h0, wd 1 (by decide), wd 2 (by decide)⟩

/-- **A call of `malloc`**, with the block's alignment. -/
theorem mallocAG {lines : Nat → BitVec 64 × Nat} {bl : List Region} {pv : VecHdr} {σ : RtState} {i : Nat} (hmal : MallocSpec c.rt S') (hSi : Fits c S') (he : LEntry c) (h : AtCall k c lines bl sp pf pv σ "malloc" i st) {n : Nat} (hn : (reg st.data .rdi).toNat = n) (hpos : 0 < n)
    (null : ∀ st', NullB k s0 c lines bl sp pf pv i "malloc" st' → Goes k s0 M st')
    (ok : ∀ st', NewB k c lines bl sp pf pv i n st st' → MallocAligned n (reg st'.data .rax) → Goes k s0 M st') : Goes k s0 M st := by
  refine Goes.cpsR (P := fun st' ↦ ∃ σ', st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ LSt c.dc 16 (Keep c σ st.data.dmem) [(0, 16)] st.data σ' st'.data ∧
      ((reg st'.data .rax = 0 ∧ LRun c lines bl sp pf pv σ' st'.data ∧ Host.refuses) ∨ (Got c lines bl sp pf pv σ st.data.dmem (reg st'.data .rax) n σ' st'.data ∧ MallocAligned n (reg st'.data .rax))))
    (fun R cont ↦ h.run.mallocA hmal hSi he h.rsp h.df h.pc hn hpos fun st' σ' a1 a2 a3 a4 ↦ cont st' ⟨σ', a1, a2, a3, a4⟩) ?_
  rintro st' ⟨σ', h1, h2, L, h4⟩ hre hr0
  have L' := L.sub (X' := KeepBut c σ st.data.dmem (fun _ ↦ False) fun _ ↦ False) fun q hq ↦ hq.1
  rcases h4 with ⟨h4, R, why⟩ | ⟨⟨h4, R, -⟩, hal⟩
  · exact null st' ⟨h4, ⟨σ', h.back he h1 h2 L' (fun q hq ↦ (hq.elim id id).elim) R⟩, ⟨st, ⟨hr0, h.pc, h1.symm⟩, hre, by rw [L.rsp, h.rsp, BitVec.add_assoc]; rfl, h4⟩, why⟩
  · exact ok st' ⟨h4, ⟨σ', h.back he h1 h2 L' (fun q hq ↦ (hq.elim id id).elim) R⟩, h2, fun K hK ↦ L.eff fun b hb q hq ↦ (hK b hb).keep he h.run hq⟩ hal

/-- **The next claim's weights** (9792 to 9845), or a refused allocation. -/
theorem nexts (hp : Placed code k) (he : LEntry c) (hmal : MallocSpec c.rt S') (hS : Fits c S') (H : CsAt k c P rw' T Q Eb C s y np nr cs K d0 sp pf g 9792 1600 st)
    (cont : ∀ st' w1, LtAt k c P rw' T Q Eb C w1 s y np nr cs K d0 sp pf g (clF g 1600) 9845 1600 st' → w1.toNat % 8 = 0 → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨lines, pv, σ, A⟩ := H.at_
  refine walk0 hp he A 9794 (fx := [.got "malloc"]) mlRun (by decide) fun F hF s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have C1 := W1.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E1 := E1 (bC C Eb T Q K) fun _ h ↦ .inl h
  have g1 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toMl.regs → reg s1.data r = v.eval _ := fun h ↦ W1.regs _ h
  have sb : ∀ b ∈ bE T Q K, b ∈ bC C Eb T Q K := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  refine mallocAG hmal hS he C1 (n := 38400) (by rw [show reg s1.data .rdi = _ from g1 (v := .lit 38400) (by simp [toMl])]; rfl) (by decide) (fun s2 N2 ↦ ?_) fun s2 N2 hal ↦ ?_
  · obtain ⟨σ2, a2⟩ := N2.at_
    refine walk0 hp he a2 0 (fx := []) thRun (by decide) fun F hF s3 W3 b3 E3 ↦ ?_
    rcases List.mem_cons.mp hF with rfl | hF
    · have := W3.conds (raxZ, false) (by simp [toTh])
      rw [raxZ_ev, show (oE _ c _ _ _ _).regs .rax = _ from N2.rax] at this
      cases this
    · obtain rfl := List.mem_singleton.mp hF
      exact refuse hp he (i := 10738) ⟨b3, W3.stop⟩ th0Run call_9793 rfl N2.null a2.pc W3.reach N2.why
  obtain ⟨σ2, a2⟩ := N2.at_
  generalize hw1 : reg s2.data .rax = w1 at *
  have E2 := N2.eff (bC C Eb T Q K) fun _ h ↦ .inl h
  refine walk0 hp he a2 0 (fx := []) thRun (by decide) fun F hF s3 W3 b3 E3 ↦ ?_
  have E3 := E3 (bC C Eb T Q K) fun _ h ↦ .inl (List.mem_cons_of_mem _ h)
  rcases List.mem_cons.mp hF with rfl | hF
  swap
  · obtain rfl := List.mem_singleton.mp hF
    have := W3.conds (raxZ, true) (by simp [toNull])
    rw [raxZ_ev, show (oE _ c _ _ _ _).regs .rax = _ from hw1] at this
    exact absurd (eq_of_beq this) (hw1 ▸ N2.ne)
  have g3 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toTh.regs → reg s3.data r = v.eval _ := fun h ↦ W3.regs _ h
  have l2 := (H.ln.eff E1 (by decide) sb).eff E2 (by decide) sb
  have o0 : ∀ {a j : Nat}, 16 ≤ a → a ≤ j → OffR [(0, 16)] j := fun {a j} h1 h2 ab hab hin ↦ by
    obtain rfl := List.mem_singleton.mp hab
    have : j < 16 := hin.2
    omega
  have v1 : L2 s3.data .mm1 (toF y).c0 (toF y).c1 := by
    obtain ⟨S3, hm3, hmo⟩ := W3.raw
    simp only [toTh, Bool.and_eq_true] at hmo
    obtain ⟨_, p0, e0⟩ := laneIs_get hmo.1 (by decide) hm3
    obtain ⟨_, p1, e1⟩ := laneIs_get hmo.2 (by decide) hm3
    rw [of_decide_eq_true p0] at e0
    rw [of_decide_eq_true p1] at e1
    exact ⟨e0.trans (oE_fl l2.y0), e1.trans (oE_fl l2.y1)⟩
  have h0 : LtAt k c P rw' T Q Eb C w1 s y np nr cs K d0 sp pf g (clF g 1600) 9802 0 s3 := ⟨⟨_, _, _, b3, W3.stop⟩, l2.eff E3 (by decide) sb,
    (g3 (v := .reg .rbx) (by simp [toTh, ProveLayer.same])).trans ((N2.saved .rbx rfl).trans ((g1 (v := .reg .rbx) (by simp [toMl, ProveLayer.same])).trans H.rbx)), (g3 (v := fL 8) (by simp [toTh])).trans (oE_fl (l2.hd.tw (8, _) (by simp [twL]))),
    (g3 (v := .reg .rax) (by simp [toTh])).trans hw1, g3 (v := .lit 16) (by simp [toTh]), g3 (v := .lit 0) (by simp [toTh]), g3 (v := .lit 6144) (by simp [toTh]), v1,
    fr_els E3 (fr_els E2 (fr_els E1 H.gs (fun j h _ ↦ o0 (by decide) h) (by decide)) (fun j h _ ↦ o0 (by decide) h) (by decide)) (fun j h _ ↦ o0 (by decide) h) (by decide),
    fr_els E3 (fr_els E2 (fr_els E1 H.cl (fun j h _ ↦ o0 (by decide) h) (by decide)) (fun j h _ ↦ o0 (by decide) h) (by decide)) (fun j h _ ↦ o0 (by decide) h) (by decide), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  have loop : ∀ {m n : Nat} {st : MachineState}, n + m = 1600 → 0 < m → LtAt k c P rw' T Q Eb C w1 s y np nr cs K d0 sp pf g (clF g 1600) 9802 n st → Goes k s0 M st := by
    intro m
    induction m with
    | zero => exact fun _ h ↦ absurd h (Nat.lt_irrefl 0)
    | succ m ih =>
      intro n st hn _ H
      refine H.turn hp he (by omega) fun st' H' ↦ ?_
      by_cases e : n = 1599
      · subst e; exact cont st' w1 H' (hal 3 (by decide) (by decide))
      · rw [ite_eq_right e] at H'; exact ih (by omega) (by omega) H'
  exact loop (m := 1600) rfl (by decide) h0

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.lanes
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.cols
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.nexts
