module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.MergeLoop

/-!
# `drift::sort`'s physical merge from the end

The right run, the shorter, is in the scratch. `md_step`: from `md`, the last entry of the left run's
rest when the scratch's last key is below its, else the scratch's, goes to the output, the gap's last
entry; the run it came from is one entry shorter. With a run done the scratch's rest fills the gap
(`to_mf`). `md_run`: by induction on the entries left, the merge reaches `mf`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **A leaf to the merge from the end** (`md`), its state and pointers given. -/
theorem to_md (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {C : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + md.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' C md p Sy (writable C) = true)
    (e17 : gOf σ' (C.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 F)
    (e18 : gOf σ' (C.envAt k g st.data) 18 = gotAddr "memcpy") {n : Nat}
    (hQ : PMd m0 xs eager n (gOf σ' (C.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 xs eager n))
      (gOf σ' (C.envAt k g st.data)) s := by
  obtain ⟨W, A, G, V, B, N, R, rs, ds, h, -, hA0, hV0, -, h60, h62, h59, h61, h58⟩ := id hQ
  have hlen := h.perm.length_eq
  simp only [List.length_append] at hlen
  have hfit := h.fit
  refine leaf3 hb hS hA hcA frameCut_md (j2 := 61) (j3 := 62) (j4 := 58) rfl rfl rfl rfl (by decide) hm hpc
    hok e17 e18
    (by rw [h61]; exact Kit.swin_regionOk hb (by decide) (by decide) (by decide) (by omega))
    (by rw [h62]; exact Kit.vwin_regionOk hb (by decide) (by decide) (by decide) (by omega))
    (by rw [h58]; exact Kit.vwin_regionOk hb (by decide) (by decide) (by decide) (by omega))
    (by rw [h61, h62]; exact sv_apart hb (by omega) (by omega))
    (by rw [h61, h58]; exact sv_apart hb (by omega) (by omega))
    (by rw [h62, h58]; exact vv_apart hb (.inl (by omega)) (by omega) (by omega)) (fun q hq => ?_) hQ
  have hal : md.aliases = [(.var 59, 2, 32), (.var 60, 3, 32), (.var 58, 4, 0)] := rfl
  have h32 : BitVec.ofInt 64 32 = BitVec.ofNat 64 32 := rfl
  rw [hal] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show gOf σ' (C.envAt k g st.data) 59 =
      (md.envAt k (gOf σ' (C.envAt k g st.data)) s.data).base 2 + BitVec.ofInt 64 32
    rw [Kit.base_of (B := md) (r := 2) (j := 61) (n := 32) rfl, h59, h61, h32, addr_add,
      show 32 * (V.length - 1) + 32 = 32 * V.length by omega]
  · show gOf σ' (C.envAt k g st.data) 60 =
      (md.envAt k (gOf σ' (C.envAt k g st.data)) s.data).base 3 + BitVec.ofInt 64 32
    rw [Kit.base_of (B := md) (r := 3) (j := 62) (n := 32) rfl, h60, h62, h32, addr_add,
      show 32 * (W.length + (A.length - 1)) + 32 = 32 * (W.length + A.length) by omega]
  · show gOf σ' (C.envAt k g st.data) 58 =
      (md.envAt k (gOf σ' (C.envAt k g st.data)) s.data).base 4 + BitVec.ofInt 64 0
    rw [Kit.base_of (B := md) (r := 4) (j := 58) (n := 32) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]

/-- **A step's memory and pointers**, from `md`: one entry to the output, the greater key's. -/
theorem md_mem (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {n : Nat} {g : Nat → BitVec 64}
    {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 xs eager n)) g st)
    (hm : Match (md.envAt k g st.data) Sy s.data) (hw : writesWithin Sy limO = true)
    (hs : StackKept Sy = true)
    (hc : ltC.eval (md.envAt k g st.data) = true ∧ OutFrom 3 Sy = true ∨
      ltC.eval (md.envAt k g st.data) = false ∧ OutFrom 2 Sy = true) :
    ∃ W A G V B N R rs ds, Gap m0 xs eager g s.data.dmem W A G V B N R rs ds 0 ∧ A.length + V.length < n ∧
      g 55 = reg m0 .rdi + BitVec.ofNat 64 (32 * W.length) ∧
      mdR12.eval (md.envAt k g st.data) = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length)) ∧
      mdRbp.eval (md.envAt k g st.data) = reg m0 .rdx + BitVec.ofNat 64 (32 * V.length) ∧
      g 58 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length + V.length)) := by
  obtain ⟨-, -, -, -, -, W, A, G, V, B, N, R, rs, ds, h, hn, hA0, hV0, h55, h60, h62, h59, h61, h58⟩ := hA.p
  have hr0 : (md.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← Kit.base17 hA]; rfl
  have reg2 : (md.envAt k g st.data).regions[2]? = some (g 61, 32) := rfl
  have reg3 : (md.envAt k g st.data).regions[3]? = some (g 62, 32) := rfl
  have reg4 : (md.envAt k g st.data).regions[4]? = some (g 58, 32) := rfl
  have hg0 := h.gap
  -- the last entries of the left run's rest, the gap and the scratch's rest
  obtain ⟨A', x, rfl⟩ : ∃ A' x, A = A' ++ [x] :=
    ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos hA0)).symm⟩
  obtain ⟨V', v, rfl⟩ : ∃ V' v, V = V' ++ [v] :=
    ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos hV0)).symm⟩
  obtain ⟨G', w, rfl⟩ : ∃ G' w, G = G' ++ [w] :=
    ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
  have hfit := h.fit
  have hshort := h.short
  have hscan := h.scan
  have hsum := h.sum
  have lA : (A' ++ [x]).length = A'.length + 1 := by simp
  have lV : (V' ++ [v]).length = V'.length + 1 := by simp
  have lG : (G' ++ [w]).length = G'.length + 1 := by simp
  have hx : EntAt st.data.dmem (g 62) x := by
    have lWA : (W ++ A').length = W.length + A'.length := by simp
    rw [addr_congr h62 (show _ = 32 * (W ++ A').length by omega)]
    exact elems_mid (P := W ++ A') (x := x) (Q := G' ++ [w] ++ B ++ N ++ R)
      (by simpa only [List.append_assoc] using h.slice)
  have hv : EntAt st.data.dmem (g 61) v := by
    rw [addr_congr h61 (show _ = 32 * 0 + 32 * V'.length by omega), ← addr_add]
    exact elems_mid (P := V') (x := v) (Q := []) (by rw [List.append_nil]; exact h.scr)
  have hold : W ++ (A' ++ [x]) ++ (G' ++ [w]) ++ B ++ N ++ R = (W ++ (A' ++ [x]) ++ G') ++ [w] ++ (B ++ N ++ R) := by
    simp only [List.append_assoc]
  have hj : g 58 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W ++ (A' ++ [x]) ++ G').length) := by
    have lP : (W ++ (A' ++ [x]) ++ G').length = W.length + (A' ++ [x]).length + G'.length := by
      rw [List.length_append, List.length_append]
    exact addr_congr h58 (by omega)
  have y60 : (Sym.var 60).eval (md.envAt k g st.data) =
      reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + (A' ++ [x]).length)) := h60
  have y59 : (Sym.var 59).eval (md.envAt k g st.data) = reg m0 .rdx + BitVec.ofNat 64 (32 * (V' ++ [v]).length) := h59
  rcases hc with ⟨hlt, ho⟩ | ⟨hlt, ho⟩
  · -- the left run's last entry
    obtain ⟨hv', hscr, hst⟩ := gap_write hb hS hA frameCut_md (j4 := 58) rfl hm hw hs hr0 h hold hj
      (ent_leaf hm reg4 reg3 (outFrom_spec ho) hx)
    have hp : (W ++ A' ++ (V' ++ [v] ++ ([x] ++ (B ++ N ++ R)))).Perm xs :=
      ((perm_swap3 (V' ++ [v]) [x] (B ++ N ++ R)).append_left (W ++ A')).trans
        (by simpa only [List.append_assoc] using h.perm)
    refine ⟨W, A', [x] ++ G', V' ++ [v], [x] ++ B, N, R, rs, ds,
      { h with
        slice := by simpa only [List.append_assoc] using hv'
        gap := by simp only [List.length_append, List.length_singleton]; omega
        scr := hscr
        perm := by simpa only [List.append_assoc] using hp
        stack := hst
        scan := by simp only [List.length_append, List.length_singleton]; omega
        sum := by simp only [List.length_append, List.length_singleton]; omega }, ?_, h55, ?_, ?_, ?_⟩
    · omega
    · exact ptr_dec (ptr_inc (t := 0) (step32_zero (not_false_of hlt)) y60 rfl) (by omega)
    · exact ptr_dec (ptr_inc (t := 1) (step32_one hlt) y59 rfl) (by omega)
    · exact addr_congr h58 (by omega)
  · -- the scratch's last entry
    obtain ⟨hv', hscr, hst⟩ := gap_write hb hS hA frameCut_md (j4 := 58) rfl hm hw hs hr0 h hold hj
      (ent_leaf hm reg4 reg2 (outFrom_spec ho) hv)
    refine ⟨W, A' ++ [x], G', V', [v] ++ B, N, R, rs, ds,
      { h with
        slice := by simpa only [List.append_assoc] using hv'
        gap := by omega
        scr := (Kit.elems_split hscr).1
        fit := by omega
        short := by omega
        perm := by simpa only [List.append_assoc] using h.perm
        stack := hst
        scan := by simp only [List.length_append, List.length_singleton]; omega
        sum := by simp only [List.length_append, List.length_singleton]; omega }, ?_, h55, ?_, ?_, ?_⟩
    · omega
    · exact ptr_dec (ptr_inc (t := 1) (step32_one (not_true_of hlt)) y60 rfl) (by omega)
    · exact ptr_dec (ptr_inc (t := 0) (step32_zero hlt) y59 rfl) (by omega)
    · exact addr_congr h58 (by omega)

/-- **From `md`**: one entry to the output, then the next step, or, a run done, the scratch's rest
copied (`mf`). -/
theorem md_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    (hcpy : MemcpySpec rt (S - F)) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 xs eager n)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ n' < n, ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 xs eager n')) g' st' ∧
        KeepM g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 xs eager)) g' st' ∧ KeepM g g')) st := by
  have hb := pre_base hpre
  have h14 : xs.length ≤ 2 ^ 14 := hpre.2.2.2.2.2.1
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := md) (r := 1) (j := 18) (n := 8) rfl] at this
  have hg3 : g 3 = reg m0 .rdx + BitVec.ofNat 64 (32 * 0) :=
    (hA.fixed.regs .rdx).trans (BitVec.add_zero _).symm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s0, s1, s2, s3, s4, s5, -⟩ :=
    wMerge_stack
  obtain ⟨o0, o1, o2, o3, o4, o5, w0, w1, w2, w3, w4, w5⟩ := wMd_out
  obtain ⟨c0, c2, c3, c5⟩ := wMd_call
  -- a run done: the scratch's rest copied
  have toMf : ∀ {Sy : SState} {s : MachineState}, Match (md.envAt k g st.data) Sy s.data →
      Stop.Ok (md.envAt k g st.data) k s (.call "memcpy" 243) →
      callOk2 [] [] [] md mf 2 Sy (writable md) clim3 [] = true → MdCall Sy = true →
      writesWithin Sy limO = true → StackKept Sy = true →
      (ltC.eval (md.envAt k g st.data) = true ∧ OutFrom 3 Sy = true ∨
        ltC.eval (md.envAt k g st.data) = false ∧ OutFrom 2 Sy = true) →
      Eventually (step1 Host.exe) (fun st' =>
        ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 xs eager)) g' st' ∧ KeepM g g') s := by
    intro Sy s hm hpc hok hcall hw hs hc
    obtain ⟨W, A, G, V, B, N, R, rs, ds, h, -, -, e12, ebp, -⟩ := md_mem hb hS hA hm hw hs hc
    unfold MdCall at hcall
    simp only [Bool.and_eq_true, beq_iff_eq] at hcall
    obtain ⟨⟨⟨r0, r1⟩, r2⟩, r3⟩ := hcall
    refine to_mf hb hS hcpy hA frameCut_md (j2 := 61) (j3 := 62) (j4 := 58) rfl rfl hm r0 hpc hok e18 h ?_ ?_ ?_
    · show s.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ r1]
      exact e12
    · show s.data.regs.get64 .rsi = _
      rw [hm.regs .rsi _ r2]
      exact hg3
    · show s.data.regs.get64 .rdx = _
      rw [hm.regs .rdx _ r3]
      show BinOp.apply .sub .W64 (mdRbp.eval (md.envAt k g st.data)) (g 3) = _
      rw [ebp, hg3]
      exact sub_addr _ (by omega)
  -- both runs left: the next step
  have toMd : ∀ {Sy : SState} {s : MachineState}, Match (md.envAt k g st.data) Sy s.data →
      s.pc = Host.addrOf (k + md.i) → edgeOkF 18 σMdN md md 2 Sy (writable md) = true →
      writesWithin Sy limO = true → StackKept Sy = true →
      (!(CmpOp.apply .eq .W64 (mdRbp.eval (md.envAt k g st.data)) (g 3))) = true →
      CmpOp.apply .eq .W64 (mdR12.eval (md.envAt k g st.data)) (g 55) = false →
      (ltC.eval (md.envAt k g st.data) = true ∧ OutFrom 3 Sy = true ∨
        ltC.eval (md.envAt k g st.data) = false ∧ OutFrom 2 Sy = true) →
      ∃ n' < n, ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 xs eager n')) g' s ∧
        KeepM g g' := by
    intro Sy s hm hpc hok hw hs t1 t2 hc
    obtain ⟨W, A, G, V, B, N, R, rs, ds, h, hn, h55, e12, ebp, e58⟩ := md_mem hb hS hA hm hw hs hc
    have hlen := h.perm.length_eq
    simp only [List.length_append] at hlen
    rw [ebp, hg3, addr_eq _ (by omega) (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at t1
    rw [e12, h55, addr_eq _ (by omega) (by omega), decide_eq_false_iff_not] at t2
    refine ⟨_, hn, _, to_md hb hS hA frameCut_md hm hpc hok e17 e18
      ⟨W, A, G, V, B, N, R, rs, ds, h.ghost rfl rfl rfl rfl rfl rfl, rfl, by omega, by omega, h55, e12, ?_, ebp, ?_,
        ?_⟩, rfl, rfl⟩
    · exact ptr_dec' (E := md.envAt k g st.data) (y := mdR12) e12 (by omega)
    · exact ptr_dec' (E := md.envAt k g st.data) (y := mdRbp) ebp (by omega)
    · exact ptr_dec (y := .var 58) (E := md.envAt k g st.data) e58 (by omega)
  exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMd ⟨rfl, trivial, rfl, rfl, trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => (toMf hm hpc okMdMf c0 w0 s0 (.inl ⟨hc.2.1, o0⟩)).mono fun _ h => .inr h,
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inl (toMd hm hpc okMdMd w1 s1 hc.1 hc.2.1 (.inl ⟨hc.2.2.1, o1⟩))),
      fun s ⟨hm, hc, hpc⟩ => (toMf hm hpc okMdMf2 c2 w2 s2 (.inl ⟨hc.2.2.1, o2⟩)).mono fun _ h => .inr h,
      fun s ⟨hm, hc, hpc⟩ => (toMf hm hpc okMdMf3 c3 w3 s3 (.inr ⟨hc.2.1, o3⟩)).mono fun _ h => .inr h,
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inl (toMd hm hpc okMdMd2 w4 s4 hc.1 hc.2.1 (.inr ⟨hc.2.2.1, o4⟩))),
      fun s ⟨hm, hc, hpc⟩ => (toMf hm hpc okMdMf4 c5 w5 s5 (.inr ⟨hc.2.2.1, o5⟩)).mono fun _ h => .inr h, trivial⟩

/-- **The merge from the end runs to `mf`**: by induction on the entries left. -/
theorem md_run (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    (hcpy : MemcpySpec rt (S - F)) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 F (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMd m0 xs eager n)) g st →
      Eventually (step1 Host.exe) (fun st' =>
        ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 xs eager)) g' st' ∧ KeepM g g') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hA
    refine Eventually.bind (md_step hp hS hpre hcpy hA) fun s h => ?_
    rcases h with ⟨n', hn, g1, h, e1⟩ | h
    · exact (ih n' hn h).mono fun _ ⟨g2, h2, e2⟩ => ⟨g2, h2, e1.trans e2⟩
    · exact .done _ h

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
