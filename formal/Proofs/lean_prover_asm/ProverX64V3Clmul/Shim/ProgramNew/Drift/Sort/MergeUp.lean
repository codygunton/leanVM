module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.MergeDown

/-!
# `drift::sort`'s physical merge from the start

The left run, not the longer, is in the scratch. `mu_step`: from `mu`, the first entry of the right
run's rest when its key is below the scratch's first, else the scratch's, goes to the output, the gap's
first entry; the run it came from is one entry shorter. With a run done the scratch's rest fills the gap
(`to_mf`). `mu_run`: by induction on the entries left, the merge reaches `mf`. `mc_step`: after the
shorter run's copy, the merge from the start or from the end. `cp_run`: a physical merge, whole.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)
open Kit (Base Hv)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {E : Env}

/-- A base and `32` times a count, as the code computes it. -/
theorem base_shl5 {a i : Sym} {p : BitVec 64} {n : Nat} (ha : a.eval E = p) (hi : (i.eval E).toNat = n)
    (hn : n ≤ 2 ^ 20) : (add64 a (shl5 i)).eval E = p + BitVec.ofNat 64 (32 * n) := by
  have e := shl5_eval (E := E) (a := i) (i := n) hi hn
  show BinOp.apply .add .W64 (a.eval E) ((shl5 i).eval E) = _
  rw [e, ha]
  simp only [BinOp.apply, low_W64, ext_W64]

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **A leaf to the merge from the start** (`mu`), its state and pointers given. -/
theorem to_mu (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {C : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + mu.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' C mu p Sy (writable C) = true)
    (e17 : gOf σ' (C.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 F)
    (e18 : gOf σ' (C.envAt k g st.data) 18 = gotAddr "memcpy") {n : Nat}
    (hQ : PMu m0 xs eager n (gOf σ' (C.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 xs eager n))
      (gOf σ' (C.envAt k g st.data)) s := by
  obtain ⟨W, A, G, V, B, N, R, rs, ds, o, h, -, hV0, hB0, h63, h64, -, h65⟩ := id hQ
  have hlen := h.perm.length_eq
  simp only [List.length_append] at hlen
  have hfit := h.fit
  refine leaf3 hb hS hA hcA frameCut_mu (j2 := 63) (j3 := 64) (j4 := 65) rfl rfl rfl rfl (by decide) hm hpc
    hok e17 e18
    (by rw [h63]; exact Kit.vwin_regionOk hb (by decide) (by decide) (by decide) (by omega))
    (by rw [h64]; exact Kit.swin_regionOk hb (by decide) (by decide) (by decide) (by omega))
    (by rw [h65]; exact Kit.vwin_regionOk hb (by decide) (by decide) (by decide) (by omega))
    (by rw [h63, h64]; exact apart_symm (sv_apart hb (by omega) (by omega)))
    (by rw [h63, h65]; exact vv_apart hb (.inr (by omega)) (by omega) (by omega))
    (by rw [h64, h65]; exact sv_apart hb (by omega) (by omega)) (fun q hq => ?_) hQ
  have hal : mu.aliases = [(.var 63, 2, 0), (.var 64, 3, 0), (.var 65, 4, 0)] := rfl
  have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
  rw [hal] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show gOf σ' (C.envAt k g st.data) 63 =
      (mu.envAt k (gOf σ' (C.envAt k g st.data)) s.data).base 2 + BitVec.ofInt 64 0
    rw [Kit.base_of (B := mu) (r := 2) (j := 63) (n := 32) rfl, h0, BitVec.add_zero]
  · show gOf σ' (C.envAt k g st.data) 64 =
      (mu.envAt k (gOf σ' (C.envAt k g st.data)) s.data).base 3 + BitVec.ofInt 64 0
    rw [Kit.base_of (B := mu) (r := 3) (j := 64) (n := 32) rfl, h0, BitVec.add_zero]
  · show gOf σ' (C.envAt k g st.data) 65 =
      (mu.envAt k (gOf σ' (C.envAt k g st.data)) s.data).base 4 + BitVec.ofInt 64 0
    rw [Kit.base_of (B := mu) (r := 4) (j := 65) (n := 32) rfl, h0, BitVec.add_zero]

/-- **A step's memory and pointers**, from `mu`: one entry to the output, the right run's when its key
is below the scratch's, else the scratch's. -/
theorem mu_mem (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {n : Nat} {g : Nat → BitVec 64}
    {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 xs eager n)) g st)
    (hm : Match (mu.envAt k g st.data) Sy s.data) (hw : writesWithin Sy limO = true)
    (hs : StackKept Sy = true)
    (hc : ltC.eval (mu.envAt k g st.data) = true ∧ OutFrom 2 Sy = true ∨
      ltC.eval (mu.envAt k g st.data) = false ∧ OutFrom 3 Sy = true) :
    ∃ W A G V B N R rs ds o, Gap m0 xs eager g s.data.dmem W A G V B N R rs ds o ∧ V.length + B.length < n ∧
      muR12.eval (mu.envAt k g st.data) =
        reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length + V.length)) ∧
      muRsi.eval (mu.envAt k g st.data) = reg m0 .rdx + BitVec.ofNat 64 (32 * o) ∧
      g 66 = reg m0 .rdx + BitVec.ofNat 64 (32 * (o + V.length)) ∧
      (add64 (.lit 32) (.var 65)).eval (mu.envAt k g st.data) =
        reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length)) := by
  obtain ⟨-, -, -, -, -, W, A, G, V, B, N, R, rs, ds, o, h, hn, hV0, hB0, h63, h64, h66, h65⟩ := hA.p
  have hr0 : (mu.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← Kit.base17 hA]; rfl
  have reg2 : (mu.envAt k g st.data).regions[2]? = some (g 63, 32) := rfl
  have reg3 : (mu.envAt k g st.data).regions[3]? = some (g 64, 32) := rfl
  have reg4 : (mu.envAt k g st.data).regions[4]? = some (g 65, 32) := rfl
  have hg0 := h.gap
  -- the first entries of the right run's rest, the gap and the scratch's rest
  have split : ∀ {L : List Ent}, 0 < L.length → ∃ z L', L = [z] ++ L' := fun {L} hL => by
    cases L with
    | nil => cases hL
    | cons z L' => exact ⟨z, L', rfl⟩
  obtain ⟨y, B', rfl⟩ := split hB0
  obtain ⟨v, V', rfl⟩ := split hV0
  obtain ⟨w, G', rfl⟩ := split (L := G) (by omega)
  have hfit := h.fit
  have hshort := h.short
  have hscan := h.scan
  have hsum := h.sum
  have lB : ([y] ++ B').length = B'.length + 1 := by simp
  have lV : ([v] ++ V').length = V'.length + 1 := by simp
  have lG : ([w] ++ G').length = G'.length + 1 := by simp
  have hy : EntAt st.data.dmem (g 63) y := by
    have lP : (W ++ A ++ ([w] ++ G')).length = W.length + A.length + ([w] ++ G').length := by
      rw [List.length_append, List.length_append]
    rw [addr_congr h63 (show _ = 32 * (W ++ A ++ ([w] ++ G')).length by omega)]
    exact elems_mid (P := W ++ A ++ ([w] ++ G')) (x := y) (Q := B' ++ N ++ R)
      (by simpa only [List.append_assoc] using h.slice)
  have hv : EntAt st.data.dmem (g 64) v := by
    rw [addr_congr h64 (show _ = 32 * o + 32 * ([] : List Ent).length by simp), ← addr_add]
    exact elems_mid (P := []) (x := v) (Q := V') h.scr
  have hold : W ++ A ++ ([w] ++ G') ++ ([y] ++ B') ++ N ++ R =
      (W ++ A) ++ [w] ++ (G' ++ ([y] ++ B') ++ N ++ R) := by
    simp only [List.append_assoc]
  have hj : g 65 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W ++ A).length) := by
    have lP : (W ++ A).length = W.length + A.length := by simp
    exact addr_congr h65 (by omega)
  have y63 : (Sym.var 63).eval (mu.envAt k g st.data) =
      reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length + ([v] ++ V').length)) := h63
  have y64 : (Sym.var 64).eval (mu.envAt k g st.data) = reg m0 .rdx + BitVec.ofNat 64 (32 * o) := h64
  have y65 : (Sym.var 65).eval (mu.envAt k g st.data) =
      reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length)) := h65
  have l32 : (Sym.lit 32).eval (mu.envAt k g st.data) = BitVec.ofNat 64 (32 * 1) := rfl
  rcases hc with ⟨hlt, ho⟩ | ⟨hlt, ho⟩
  · -- the right run's first entry
    obtain ⟨hv', hscr, hst⟩ := gap_write hb hS hA frameCut_mu (j4 := 65) rfl hm hw hs hr0 h hold hj
      (ent_leaf hm reg4 reg2 (outFrom_spec ho) hy)
    have lA : (A ++ [y]).length = A.length + 1 := by simp
    have hp : (W ++ A ++ ([y] ++ ([v] ++ V' ++ (B' ++ N ++ R)))).Perm xs :=
      ((perm_swap3 [y] ([v] ++ V') (B' ++ N ++ R)).append_left (W ++ A)).trans
        (by simpa only [List.append_assoc] using h.perm)
    refine ⟨W, A ++ [y], G' ++ [y], [v] ++ V', B', N, R, rs, ds, o,
      { h with
        slice := by simpa only [List.append_assoc] using hv'
        gap := by rw [List.length_append, List.length_singleton]; omega
        scr := hscr
        perm := by simpa only [List.append_assoc] using hp
        stack := hst
        scan := by omega
        sum := by omega }, by omega, ?_, ?_, h66, ?_⟩
    · exact ptr_inc (t := 1) (step32_one hlt) y63 (by omega)
    · exact ptr_inc (t := 0) (step32_zero (not_false_of hlt)) y64 rfl
    · exact ptr_inc (t := 1) l32 y65 (by omega)
  · -- the scratch's first entry
    obtain ⟨hv', hscr, hst⟩ := gap_write hb hS hA frameCut_mu (j4 := 65) rfl hm hw hs hr0 h hold hj
      (ent_leaf hm reg4 reg3 (outFrom_spec ho) hv)
    have lA : (A ++ [v]).length = A.length + 1 := by simp
    have hscr2 : ElemsAt EntAt 32 s.data.dmem (reg m0 .rdx + BitVec.ofNat 64 (32 * (o + 1))) V' := by
      have := (Kit.elems_split hscr).2
      rwa [off, addr_add, List.length_singleton, show 32 * o + 32 * 1 = 32 * (o + 1) by omega] at this
    refine ⟨W, A ++ [v], G', V', [y] ++ B', N, R, rs, ds, o + 1,
      { h with
        slice := by simpa only [List.append_assoc] using hv'
        gap := by omega
        scr := hscr2
        fit := by omega
        short := by omega
        perm := by simpa only [List.append_assoc] using h.perm
        stack := hst
        scan := by omega
        sum := by omega }, by omega, ?_, ?_, ?_, ?_⟩
    · exact ptr_inc (t := 0) (step32_zero hlt) y63 (by omega)
    · exact ptr_inc (t := 1) (step32_one (not_true_of hlt)) y64 rfl
    · exact addr_congr h66 (by omega)
    · exact ptr_inc (t := 1) l32 y65 (by omega)

/-- **From `mu`**: one entry to the output, then the next step, or, a run done, the scratch's rest
copied (`mf`). -/
theorem mu_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    (hcpy : MemcpySpec rt (S - F)) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 xs eager n)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ n' < n, ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 xs eager n')) g' st' ∧
        KeepM g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 xs eager)) g' st' ∧ KeepM g g')) st := by
  have hb := pre_base hpre
  have h14 : xs.length ≤ 2 ^ 14 := hpre.2.2.2.2.2.1
  have hnws := hb.s_region.1.1
  unfold NoWrap at hnws
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := mu) (r := 1) (j := 18) (n := 8) rfl] at this
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s0, s1, s2, s3,
    s4, s5, -⟩ := wMerge_stack
  obtain ⟨o0, o1, o2, o3, o4, o5, w0, w1, w2, w3, w4, w5⟩ := wMu_out
  obtain ⟨c0, c2, c3, c5⟩ := wMu_call
  -- a run done: the scratch's rest copied
  have toMf : ∀ {Sy : SState} {s : MachineState}, Match (mu.envAt k g st.data) Sy s.data →
      Stop.Ok (mu.envAt k g st.data) k s (.call "memcpy" 243) →
      callOk2 [] [] [] mu mf 2 Sy (writable mu) clim3 [] = true → MuCall Sy = true →
      writesWithin Sy limO = true → StackKept Sy = true →
      (ltC.eval (mu.envAt k g st.data) = true ∧ OutFrom 2 Sy = true ∨
        ltC.eval (mu.envAt k g st.data) = false ∧ OutFrom 3 Sy = true) →
      Eventually (step1 Host.exe) (fun st' =>
        ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 xs eager)) g' st' ∧ KeepM g g') s := by
    intro Sy s hm hpc hok hcall hw hs hc
    obtain ⟨W, A, G, V, B, N, R, rs, ds, o, h, -, -, esi, e66, e65⟩ := mu_mem hb hS hA hm hw hs hc
    unfold MuCall at hcall
    simp only [Bool.and_eq_true, beq_iff_eq] at hcall
    obtain ⟨⟨⟨r0, r1⟩, r2⟩, r3⟩ := hcall
    refine to_mf hb hS hcpy hA frameCut_mu (j2 := 63) (j3 := 64) (j4 := 65) rfl rfl hm r0 hpc hok e18 h ?_ ?_ ?_
    · show s.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ r1]
      exact e65
    · show s.data.regs.get64 .rsi = _
      rw [hm.regs .rsi _ r2]
      exact esi
    · show s.data.regs.get64 .rdx = _
      rw [hm.regs .rdx _ r3]
      show BinOp.apply .sub .W64 (g 66) (muRsi.eval (mu.envAt k g st.data)) = _
      rw [e66, esi]
      exact sub_addr _ (by omega)
  -- both runs left: the next step
  have toMu : ∀ {Sy : SState} {s : MachineState}, Match (mu.envAt k g st.data) Sy s.data →
      s.pc = Host.addrOf (k + mu.i) → edgeOkF 18 σMuN mu mu 2 Sy (writable mu) = true →
      writesWithin Sy limO = true → StackKept Sy = true →
      (!(CmpOp.apply .eq .W64 (muR12.eval (mu.envAt k g st.data))
        ((add64 (.var 5) scan32).eval (mu.envAt k g st.data)))) = true →
      CmpOp.apply .eq .W64 (muRsi.eval (mu.envAt k g st.data)) (g 66) = false →
      (ltC.eval (mu.envAt k g st.data) = true ∧ OutFrom 2 Sy = true ∨
        ltC.eval (mu.envAt k g st.data) = false ∧ OutFrom 3 Sy = true) →
      ∃ n' < n, ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 xs eager n')) g' s ∧
        KeepM g g' := by
    intro Sy s hm hpc hok hw hs t1 t2 hc
    obtain ⟨W, A, G, V, B, N, R, rs, ds, o, h, hn, e12, esi, e66, e65⟩ := mu_mem hb hS hA hm hw hs hc
    have hlen := h.perm.length_eq
    simp only [List.length_append] at hlen
    have hfit := h.fit
    have hend : (add64 (.var 5) scan32).eval (mu.envAt k g st.data) =
        reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length + V.length + B.length)) :=
      base_shl5 (E := mu.envAt k g st.data) (a := .var 5) (i := .var 23) (hA.fixed.regs .rdi) h.scan (by omega)
    rw [e12, hend, addr_eq _ (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at t1
    have hV : V.length ≠ 0 := fun h0 => by
      rw [esi, e66, h0, Nat.add_zero] at t2
      simp [CmpOp.apply] at t2
    exact ⟨_, hn, _, to_mu hb hS hA frameCut_mu hm hpc hok e17 e18
      ⟨W, A, G, V, B, N, R, rs, ds, o, h.ghost rfl rfl rfl rfl rfl rfl, rfl, by omega, by omega, e12, esi, e66,
        e65⟩, rfl, rfl⟩
  exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMu ⟨rfl, trivial, rfl, rfl, trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => (toMf hm hpc okMuMf c0 w0 s0 (.inl ⟨hc.2.1, o0⟩)).mono fun _ h => .inr h,
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inl (toMu hm hpc okMuMu w1 s1 hc.1 hc.2.1 (.inl ⟨hc.2.2.1, o1⟩))),
      fun s ⟨hm, hc, hpc⟩ => (toMf hm hpc okMuMf2 c2 w2 s2 (.inl ⟨hc.2.2.1, o2⟩)).mono fun _ h => .inr h,
      fun s ⟨hm, hc, hpc⟩ => (toMf hm hpc okMuMf3 c3 w3 s3 (.inr ⟨hc.2.1, o3⟩)).mono fun _ h => .inr h,
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inl (toMu hm hpc okMuMu2 w4 s4 hc.1 hc.2.1 (.inr ⟨hc.2.2.1, o4⟩))),
      fun s ⟨hm, hc, hpc⟩ => (toMf hm hpc okMuMf4 c5 w5 s5 (.inr ⟨hc.2.2.1, o5⟩)).mono fun _ h => .inr h, trivial⟩

/-- **The merge from the start runs to `mf`**: by induction on the entries left. -/
theorem mu_run (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    (hcpy : MemcpySpec rt (S - F)) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 F (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 xs eager n)) g st →
      Eventually (step1 Host.exe) (fun st' =>
        ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 xs eager)) g' st' ∧ KeepM g g') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hA
    refine Eventually.bind (mu_step hp hS hpre hcpy hA) fun s h => ?_
    rcases h with ⟨n', hn, g1, h, e1⟩ | h
    · exact (ih n' hn h).mono fun _ ⟨g2, h2, e2⟩ => ⟨g2, h2, e1.trans e2⟩
    · exact .done _ h

/-- **From `mc`**, the shorter run in the scratch: the merge from the start when the left run is not
longer, else from the end. -/
theorem mc_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) mc (Pq rt σ S m0 mc (PMc m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ n g', At2 k m0 F (Out σ S m0) (Hv m0) mu (Pq rt σ S m0 mu (PMu m0 xs eager n)) g' st' ∧ KeepM g g') ∨
      (∃ n g', At2 k m0 F (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 xs eager n)) g' st' ∧
        KeepM g g')) st := by
  have hb := pre_base hpre
  have h14 : xs.length ≤ 2 ^ 14 := hpre.2.2.2.2.2.1
  have hhalf : xs.length - xs.length / 2 ≤ (reg m0 .rcx).toNat := hpre.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, hmg, h49, W, X, Y, N, R, rs, ds, hv, hperm, hW, hhd, hst, hds, hN, hNR, hN49, h23, h50,
    h52, h53, h54, hX0, hY0, h55, h56, h57, hscr⟩ := hA.p
  have hlen := hperm.length_eq
  have hlen' := hlen
  simp only [List.length_append] at hlen'
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := mc) (r := 1) (j := 18) (n := 8) rfl] at this
  have hr0 : (mc.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← e17]; rfl
  have l0 : ([] : List Ent).length = 0 := rfl
  have hz : ∀ p : BitVec 64, p = p + BitVec.ofNat 64 (32 * 0) := fun p => (BitVec.add_zero p).symm
  have hend : scrEnd.eval (mc.envAt k g st.data) =
      reg m0 .rdx + BitVec.ofNat 64 (32 * min X.length Y.length) :=
    base_shl5 (E := mc.envAt k g st.data) (a := .var 3) (i := .var 56) (hA.fixed.regs .rdx) h56 (by omega)
  -- the slice, the scratch and the run stack across a leaf, which writes only the frame
  have hkeep : ∀ {Sy : SState} {s : MachineState}, Match (mc.envAt k g st.data) Sy s.data →
      writesWithin Sy (writable mc) = true → StackKept Sy = true →
      ElemsAt EntAt 32 s.data.dmem (reg m0 .rdi) (W ++ X ++ Y ++ N ++ R) ∧
        StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 F) rs ds ∧
        ∀ {V : List Ent}, V.length ≤ (reg m0 .rcx).toNat → ElemsAt EntAt 32 st.data.dmem (reg m0 .rdx) V →
          ElemsAt EntAt 32 s.data.dmem (reg m0 .rdx) V := by
    intro Sy s hm hww hs
    refine ⟨Kit.v_leaf hb hS hA frameCut_mc rfl hm hww hlen hv, stackAt_leaf hm hr0 hs hst hds, fun hV h =>
      ElemsAt.of_eq entAt_local h fun i hi => Kit.vs_leaf hb hS hA frameCut_mc rfl hm hww (.inr ?_)⟩
    have hnws := hb.s_region.1.1
    unfold NoWrap at hnws
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s0, s1, -⟩ := wMerge_stack
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMc ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ?_), fun s ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · -- the left run not longer: from the start
    have h1 : (CmpOp.apply .ult .W64 (g 52) (g 53) || CmpOp.apply .eq .W64 (g 52) (g 53)) = true := hc.1
    rw [ult_toNat, eq_toNat, h52, h53] at h1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    rw [show (if Y.length < X.length then Y else X) = X from ite_eq_right (by omega)] at hscr
    obtain ⟨hv1, hst1, hk⟩ := hkeep hm (Kit.ww_of_edgeOkF okMcMu).1 s0
    have hgap : Gap m0 xs eager g s.data.dmem W [] X X Y N R rs ds 0 :=
      { mg := hmg
        depth := h49
        slice := by rw [List.append_nil]; exact hv1
        gap := rfl
        scr := by rw [← hz]; exact hk (by omega) hscr
        fit := by omega
        short := by omega
        perm := by rw [List.append_nil]; exact hperm
        runs := hW
        bottom := hhd
        stack := hst1
        depths := hds
        next := hN
        last := hNR
        last0 := hN49
        scan := by omega
        top := h50
        sum := by omega }
    refine ⟨_, _, to_mu hb hS hA frameCut_mc hm hpc okMcMu e17 e18
      ⟨W, [], X, X, Y, N, R, rs, ds, 0, hgap.ghost rfl rfl rfl rfl rfl rfl, rfl, hX0, hY0, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
    · exact addr_congr h57 (by omega)
    · exact (hA.fixed.regs .rdx).trans (hz _)
    · exact addr_congr hend (by omega)
    · exact addr_congr h55 (by omega)
  · -- the left run longer: from the end
    have h1 : (CmpOp.apply .ult .W64 (g 52) (g 53) || CmpOp.apply .eq .W64 (g 52) (g 53)) = false := hc.1
    rw [ult_toNat, eq_toNat, h52, h53] at h1
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1
    rw [show (if Y.length < X.length then Y else X) = Y from ite_eq_left (by omega)] at hscr
    obtain ⟨hv1, hst1, hk⟩ := hkeep hm (Kit.ww_of_edgeOkF okMcMd).1 s1
    have hgap : Gap m0 xs eager g s.data.dmem W X Y Y [] N R rs ds 0 :=
      { mg := hmg
        depth := h49
        slice := by rw [List.append_nil]; exact hv1
        gap := rfl
        scr := by rw [← hz]; exact hk (by omega) hscr
        fit := by omega
        short := by omega
        perm := by rw [List.append_nil]; exact hperm
        runs := hW
        bottom := hhd
        stack := hst1
        depths := hds
        next := hN
        last := hNR
        last0 := hN49
        scan := by omega
        top := h50
        sum := by omega }
    have h5 : (Sym.var 5).eval (mc.envAt k g st.data) = reg m0 .rdi + BitVec.ofNat 64 (32 * 0) :=
      (hA.fixed.regs .rdi).trans (hz _)
    refine ⟨_, _, to_md hb hS hA frameCut_mc hm hpc okMcMd e17 e18
      ⟨W, X, Y, Y, [], N, R, rs, ds, hgap.ghost rfl rfl rfl rfl rfl rfl, rfl, hX0, hY0, h55, h57, ?_, ?_, ?_, ?_⟩,
      rfl, rfl⟩
    · exact ptr_dec' (E := mc.envAt k g st.data) (y := .var 57) h57 (by omega)
    · exact addr_congr hend (by omega)
    · exact ptr_dec' (E := mc.envAt k g st.data) (y := scrEnd) hend (by omega)
    · -- the output: `(v - 32) + 32 scan`
      show BinOp.apply .add .W64 (vm32.eval (mc.envAt k g st.data)) (scan32.eval (mc.envAt k g st.data)) = _
      have e : scan32.eval (mc.envAt k g st.data) = BitVec.ofNat 64 (32 * (W.length + X.length + Y.length)) :=
        shl5_eval (E := mc.envAt k g st.data) (a := .var 23) h23 (by omega)
      have e' : (add64 scan32 (.var 5)).eval (mc.envAt k g st.data) =
          reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + X.length + Y.length)) :=
        ptr_inc (E := mc.envAt k g st.data) e h5 (by omega)
      have e'' := ptr_dec (E := mc.envAt k g st.data) (y := add64 scan32 (.var 5)) e'
        (m' := W.length + X.length + (Y.length - 1)) (by omega)
      rw [← e'']
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g 5))
        (scan32.eval (mc.envAt k g st.data)) = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)
          (BinOp.apply .add .W64 (scan32.eval (mc.envAt k g st.data)) (g 5))
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, BitVec.add_comm (g 5)]

/-! ## A physical merge, whole -/

/-- A merge's end: the merge loop's head, the stack one below the merged top, or the push; the scan
kept. -/
abbrev MergeOut (rt : Runtime) (S : Nat) (σ : RtState) (eager : Bool) (xs : List Ent) (m0 : MachineData)
    (k : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' st ∧ ToMh g g') ∨
    ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' st ∧ g' 23 = g 23

/-- `MergeOut` from an earlier cut of the same merge. -/
theorem MergeOut.keep {g g1 : Nat → BitVec 64} (e : KeepM g g1) {st : MachineState}
    (h : MergeOut rt S σ eager xs m0 k g1 st) : MergeOut rt S σ eager xs m0 k g st :=
  h.imp (fun ⟨g', h, e'⟩ => ⟨g', h, ToMh.keep e e'⟩) fun ⟨g', h, e'⟩ => ⟨g', h, e'.trans e.1⟩

/-- **From `cp`**: the physical merge done, to `mh` or `ps`. -/
theorem cp_run (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    (hcpy : MemcpySpec rt (S - F)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (MergeOut rt S σ eager xs m0 k g) st := by
  have hmf : ∀ {s : MachineState} {g1 : Nat → BitVec 64}, KeepM g g1 →
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 xs eager)) g' s ∧ KeepM g1 g') →
      Eventually (step1 Host.exe) (MergeOut rt S σ eager xs m0 k g) s := fun e1 ⟨_, h, e2⟩ =>
    (mf_step hp hS hpre h).mono fun _ h => MergeOut.keep (e1.trans e2) h
  refine Eventually.bind (cp_step hp hS hpre hcpy hA) fun s h => ?_
  rcases h with ⟨g1, h, e1⟩ | h | h
  · refine Eventually.bind (mc_step hp hS hpre h) fun s h => ?_
    rcases h with ⟨n, g2, h, e2⟩ | ⟨n, g2, h, e2⟩
    · exact Eventually.bind (mu_run hp hS hpre hcpy n h) fun _ h => hmf (e1.trans e2) h
    · exact Eventually.bind (md_run hp hS hpre hcpy n h) fun _ h => hmf (e1.trans e2) h
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
