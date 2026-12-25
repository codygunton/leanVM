module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Finish

/-!
# `drift::sort`: the push

`ps_step`: from `ps`, the previous run (ghost 25) and its depth (49) pushed at the stack's length
(26) on every leaf (`wPs_push`, `stackAt_push`); the next run becomes the previous one. Then:
- a run's creation (`hd`) when entries are left past the next run;
- else the last push: the empty run, depth `0`, then the merge loop (`mh`) or, the stack one entry
  long, the push again (`ps`);
- with no next run the merges have left the bottom's empty run and one run of all the entries
  (`end_run`): sorted, the return; unsorted, the final `quicksort` of the whole slice, a tail call
  (`tail_post`), its limit `2 ilog2 (len | 1)` at most `28` (`limOf_le28`); only in the lazy mode.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverAsm.Commit.X64 (ult_toNat eq_toNat add_toNat sub_toNat)
open ProverAsm.Commit.X64.Absorb (shr_apply_toNat)
open ProverAsm.Model.Sort.Drift (limOf bsrS bsrS_eval or1_ne)
open Kit (Base Hv RegsOk BornApart)

set_option Elab.async false

@[expose] public section

/-! ## The stack -/

/-- **The stack after the push**: the run (25) and its depth (49) at the stack's length (26). -/
theorem stackAt_push [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {b : BitVec 64} (hb : env.regions[0]? = some (b, 792)) (hw : PushW Sy = true) {rs ds : List Nat}
    (h : StackAt env.mem0 b rs ds) (hn : (env.vars 26).toNat = rs.length) (h66 : rs.length < 66) :
    StackAt m.dmem b (rs ++ [(env.vars 25).toNat]) (ds ++ [(env.vars 49).toNat]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  have hw' := List.all_eq_true.mp hw i (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hw'
  obtain ⟨hB, hE⟩ := hw'
  have hc : (SBool.cmp .eq .W64 (.var 26) (.lit i)).eval env = decide (rs.length = i) := by
    show CmpOp.apply .eq .W64 (env.vars 26) (BitVec.ofNat 64 i) = _
    rw [eq_toNat, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hword := ProverAsm.Bus.X64.Coarsen.usize_leaf (off := 208 + 8 * i) hm hb (by omega) hE
  have hbyte : m.dmem.get? (b + BitVec.ofNat 64 (142 + i)) = some (byteOf ((pushB i).eval env) 0) := by
    rw [hm.mem 0 b 792 hb (142 + i) (by omega)]
    unfold memByte
    rw [hB]
  rcases Nat.lt_or_ge i rs.length with hlt | hge
  · have hne : decide (rs.length = i) = false := by simp; omega
    obtain ⟨hu, hby⟩ := h.2 i hlt
    have e1 : (pushE i).eval env = BitVec.ofNat 64 rs[i] := by
      show (if (SBool.cmp .eq .W64 (.var 26) (.lit i)).eval env then _ else _) = _
      rw [hc, hne]
      exact ProverAsm.Bus.X64.Coarsen.load_usize hb hu
    have e2 : (pushB i).eval env = BitVec.ofNat 64 (ds.getD i 0 % 256) := by
      show (if (SBool.cmp .eq .W64 (.var 26) (.lit i)).eval env then _ else _) = _
      rw [hc, hne]
      show Env.load env 0 (142 + i) 1 = _
      rw [Env.load_of_bytesAt (bs := [UInt8.ofNat (ds.getD i 0)]) (n := 1) rfl (by rw [Env.base_eq hb]; exact hby)]
      simp only [Int.ofBytes, List.foldr, UInt8.toNat_ofNat']
      rw [← BitVec.ofInt_natCast]
      congr 1
      omega
    refine ⟨?_, fun j hj => ?_⟩
    · rw [List.getElem_append_left hlt]
      rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1] at hword
      exact hword
    · simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      have hg : (ds ++ [(env.vars 49).toNat]).getD i 0 = ds.getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < ds.length by rw [h.1]; exact hlt)]
      rw [BitVec.add_zero, hbyte, e2, hg]
      simp only [byteOf, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getElem_singleton]
      congr 1
      apply UInt8.toNat.inj
      simp only [UInt8.toNat_ofNat']
      omega
  · have hi' : i = rs.length := by omega
    subst hi'
    have heq : decide (rs.length = rs.length) = true := by simp
    refine ⟨?_, fun j hj => ?_⟩
    · rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have e1 : (pushE rs.length).eval env = env.vars 25 := by
        show (if (SBool.cmp .eq .W64 (.var 26) (.lit rs.length)).eval env then _ else _) = _
        rw [hc, heq]; rfl
      rwa [e1] at hword
    · simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      have e2 : (pushB rs.length).eval env = UnOp.apply .trunc .W8 (env.vars 49) := by
        show (if (SBool.cmp .eq .W64 (.var 26) (.lit rs.length)).eval env then _ else _) = _
        rw [hc, heq]; rfl
      have hg : (ds ++ [(env.vars 49).toNat]).getD rs.length 0 = (env.vars 49).toNat := by
        simp [List.getD_eq_getElem?_getD, ← h.1]
      rw [BitVec.add_zero, hbyte, e2, hg]
      simp only [byteOf, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, Nat.pow_zero,
        Nat.mul_zero, Nat.div_one, List.getElem_singleton]
      congr 1
      apply UInt8.toNat.inj
      simp only [UInt8.toNat_ofNat']
      omega

/-- **The depths after the push** of a depth at most `64`, above the top's when the stack has two
entries or more. -/
theorem depthsOk_push {ds : List Nat} {d : Nat} (h : DepthsOk ds) (hd : d ≤ 64)
    (hlt : ds.length < 2 ∨ ds.getLastD 0 < d) : DepthsOk (ds ++ [d]) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact h.1 y hy
    · rw [List.mem_singleton.mp hy]; exact hd
  match ds, h, hlt with
  | [], _, _ => exact List.Pairwise.nil
  | [_], _, _ => simp
  | a :: b :: t, h, hlt =>
    obtain ⟨l, t', ht⟩ : ∃ l t', b :: t = t' ++ [l] := ⟨(b :: t).getLast (by simp),
      (b :: t).dropLast, (List.dropLast_append_getLast _).symm⟩
    have hp := h.2
    rw [ht] at hp hlt ⊢
    rw [List.drop_one, List.tail_cons] at hp
    rw [List.cons_append, List.drop_one, List.tail_cons]
    have hl : l < d := by
      have e : (a :: (t' ++ [l])).getLastD 0 = l := by
        rw [← List.cons_append, List.getLastD_eq_getLast?, List.getLast?_concat]; rfl
      rcases hlt with hlt | hlt
      · simp at hlt
      · rwa [e] at hlt
    refine List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, fun y hy z hz => ?_⟩
    rw [List.mem_singleton.mp hz]
    rcases List.mem_append.mp hy with hy | hy
    · exact Nat.lt_trans ((List.pairwise_append.mp hp).2.2 y hy l (List.mem_singleton_self _)) hl
    · rw [List.mem_singleton.mp hy]; exact hl

/-- **The end**: no next run, the depth `0`, so the stack is the bottom's empty run, and the previous
run holds all the entries. -/
theorem end_run {m0 : MachineData} {xs : List Ent} {eager : Bool} {W R : List Ent} {rs ds : List Nat}
    {prev d49 : Nat} {d : DataMem} (hl : Loop m0 xs eager W R rs ds prev d)
    (hR : R = []) (hlast : ds.length < 2 ∨ ds.getLastD 0 < d49) (h0 : d49 = 0) (hn : 0 < xs.length) :
    rs = [1] ∧ RunOk (reg m0 .rcx).toNat eager prev W := by
  obtain ⟨-, hperm, hruns, hbot, hst, -⟩ := hl
  subst hR
  have hlen := hperm.length_eq
  rw [List.append_nil] at hlen
  have h2 : rs.length < 2 := by
    rw [← hst.1]; rcases hlast with h | h
    · exact h
    · omega
  match rs, h2, hbot, hruns with
  | [], _, hbot, hruns =>
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hbot
    subst hbot
    have := (runsAt_one.mp hruns).1
    omega
  | [r], _, hbot, hruns =>
    simp only [List.cons_append, List.nil_append, List.head?_cons, Option.some.injEq] at hbot
    subst hbot
    obtain ⟨a, b, rfl, ha, hb⟩ := runsAt_two.mp hruns
    have : a = [] := List.eq_nil_of_length_eq_zero ha.1
    subst this
    exact ⟨rfl, hb⟩

/-- `x & 1` in a byte is zero exactly for even `x`. -/
theorem and1_eq (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (x.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp

/-- The limit from a bit index `b`: `2 b`. -/
theorem lim_val : ∀ b < 64, (BinOp.apply .xor .W32 (BinOp.apply .add .W32
    (BinOp.apply .xor .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 63))
    (BinOp.apply .xor .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 63))) (BitVec.ofNat 64 126)).toNat % 2 ^ 32 =
      2 * b := by
  decide +kernel

/-- **The final `quicksort`'s limit**, `2 ilog2 (n | 1)`, at most `28` for `n ≤ 2^14`. -/
theorem limOf_le28 [Kraken.Labels] {E : Env} {n fb : Sym} {N : Nat} (h : (n.eval E).toNat = N)
    (hN : N ≤ 2 ^ 14) : ((limOf n fb).eval E).toNat % 2 ^ 32 ≤ 28 := by
  have hb := bsrS_eval (E := E) (x := .bin .or .W64 n (.lit 1)) (y := fb) (or1_ne n)
  have hx : ((Sym.bin .or .W64 n (.lit 1)).eval E).toNat < 2 ^ 15 := by
    show (BinOp.apply .or .W64 (n.eval E) (BitVec.ofNat 64 1)).toNat < _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_or, BitVec.toNat_ofNat, h]
    exact Nat.or_lt_two_pow (by omega) (by decide)
  have hx0 : ((Sym.bin .or .W64 n (.lit 1)).eval E).toNat ≠ 0 := fun h0 =>
    or1_ne (E := E) n (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  have hl : Nat.log2 ((Sym.bin .or .W64 n (.lit 1)).eval E).toNat < 15 := (Nat.log2_lt hx0).mpr hx
  show (BinOp.apply .xor .W32 (BinOp.apply .add .W32
    (BinOp.apply .xor .W32 ((bsrS (.bin .or .W64 n (.lit 1)) fb).eval E) (BitVec.ofNat 64 63))
    (BinOp.apply .xor .W32 ((bsrS (.bin .or .W64 n (.lit 1)) fb).eval E) (BitVec.ofNat 64 63)))
    (BitVec.ofNat 64 126)).toNat % 2 ^ 32 ≤ 28
  rw [hb, lim_val _ (by omega)]
  omega

/-- `!(b < a) && !(b = a)`: `a < b`. -/
theorem gt_iff (a b : BitVec 64) :
    (!(CmpOp.apply .ult .W64 b a) && !(CmpOp.apply .eq .W64 b a)) = decide (a.toNat < b.toNat) := by
  rw [ult_toNat, eq_toNat]
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true]; simp; omega
  · simp only [h, decide_false]; simp; omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **From `ps`**: the push, then the next run's creation, the merge loop, the push again, the return
or the final `quicksort`. -/
theorem ps_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {L : Nat} (hqs : eager = false → QsSpec rt S L) (hL : 28 ≤ L)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 xs eager)) g' st' ∧
        (g 23).toNat < (g' 23).toNat ∧ (g' 23).toNat ≤ xs.length) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' st' ∧
        (g 23).toNat < (g' 23).toNat ∧ (g' 23).toNat ≤ xs.length) ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' st' ∧
        (g 23).toNat < (g' 23).toNat ∧ (g' 23).toNat ≤ xs.length) ∨
      DoneD rt S σ xs m0 st') st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, hmg, h49, W, N, R, rs, ds, hl, hN, hNR, h23, h26, hN49, hlast⟩ := hA.p
  obtain ⟨hv, hperm, hruns, hbot, hst, hds⟩ := id hl
  have hlen : (W ++ (N ++ R)).length = xs.length := hperm.length_eq
  have hlen' : W.length + N.length + R.length = xs.length := by simpa [Nat.add_assoc] using hlen
  have hn4 : (g 4).toNat = xs.length := by
    rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]; exact hpre.2.2.2.1
  have h14 : xs.length ≤ 2 ^ 14 := hpre.2.2.2.2.2.1
  have hpos : 0 < xs.length := hpre.2.2.2.2.1
  have hNl : N.length = (g 33).toNat / 2 := hN.1
  have h66 : rs.length < 66 := by
    have := hA.m.bounds (.var 26) 66 (by decide)
    rw [← h26]; exact this
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := ps) (r := 1) (j := 18) (n := 8) rfl] at this
  have hr0 : (ps.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← e17]; rfl
  -- The scan past the next run.
  have hX : (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)).toNat =
      W.length + N.length := by
    rw [add_toNat] <;> rw [shr_apply_toNat _ (by decide), Nat.shiftRight_eq_div_pow, Nat.pow_one] <;> omega
  have hmeas : 0 < N.length → W.length + N.length ≤ xs.length →
      (g 23).toNat < (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)).toNat ∧
        (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)).toNat ≤ xs.length :=
    fun h1 h2 => by rw [hX, h23]; omega
  have hNp : W.length < xs.length → 0 < N.length := fun hW => by
    rcases Nat.eq_zero_or_pos N.length with h | h
    · have hR := hNR (List.eq_nil_of_length_eq_zero h)
      subst hR
      simp only [List.length_nil, Nat.add_zero] at hlen'
      omega
    · exact h
  -- Each leaf: the slice kept, the stack pushed.
  have hleaf : ∀ {Sy : SState} {s : MachineState}, Match (ps.envAt k g st.data) Sy s.data →
      writesWithin Sy (writable ps) = true → PushW Sy = true →
      ElemsAt EntAt 32 s.data.dmem (reg m0 .rdi) (W ++ (N ++ R)) ∧
        StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 F) (rs ++ [(g 25).toNat]) (ds ++ [(g 49).toNat]) :=
    fun hm hww hw => ⟨Kit.v_leaf hb hS hA frameCut_ps rfl hm hww hlen hv, stackAt_push hm hr0 hw hst h26 h66⟩
  have hbot' : ∀ y, (rs ++ [(g 25).toNat] ++ [y]).head? = some 1 := fun y => by
    rw [List.head?_append, hbot]; rfl
  have hds' := depthsOk_push hds h49 hlast
  -- The last push: no entries past the next run.
  have hend : ∀ {Sy : SState} {s : MachineState} {B : Cut2} {p : Nat} {Q : List Ent → List Nat → Prop},
      Match (ps.envAt k g st.data) Sy s.data → edgeOkF 18 σPsEnd ps B p Sy (writable ps) = true →
      PushW Sy = true → xs.length ≤ W.length + N.length → Q [] (ds ++ [(g 49).toNat]) →
      Next m0 xs eager (gOf σPsEnd (ps.envAt k g st.data)) s.data.dmem Q := by
    intro Sy s B p Q hm hok hw hle hQ
    obtain ⟨hv', hst'⟩ := hleaf hm (Kit.ww_of_edgeOkF hok).1 hw
    have hR : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hR
    refine ⟨W ++ N, [], [], rs ++ [(g 25).toNat], ds ++ [(g 49).toNat],
      ⟨by simpa using hv', by simpa using hperm, runsAt_append.mpr ⟨W, N, rfl, hruns, runsAt_one.mpr hN⟩,
        hbot' _, hst', hds'⟩, (runOk_sorted [] : RunOk _ _ (2 * 0 + 1) []), fun _ => rfl, ?_, ?_, hQ⟩
    · show (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)).toNat = _
      rw [hX, List.length_append]
    · show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat = _
      rw [add_toNat (by simp; omega), List.length_append, h26]; rfl
  have h26' : (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat = rs.length + 1 := by
    rw [add_toNat (by simp; omega), h26]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPs
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ?_),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ?_)),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl ?_))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inr ?_))),
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- entries past the next run: its creation
    have hc1 : (!(CmpOp.apply .ult .W64 (g 4) (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33)
        (BitVec.ofNat 64 1)) (g 23))) && !(CmpOp.apply .eq .W64 (g 4) (BinOp.apply .add .W64
        (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)))) = true := hc.1
    rw [gt_iff, hX, hn4, decide_eq_true_eq] at hc1
    obtain ⟨hv', hst'⟩ := hleaf hm (Kit.ww_of_edgeOkF okPsHd).1 wPs_push.1
    refine ⟨_, leaf0 hb hS hA frameCut_ps frameCut_hd rfl rfl rfl rfl rfl (by decide) hm hpc okPsHd e17 e18
      ⟨hmg, W ++ N, R, rs ++ [(g 25).toNat], ds ++ [(g 49).toNat],
        ⟨by simpa using hv', by simpa using hperm, runsAt_append.mpr ⟨W, N, rfl, hruns, runsAt_one.mpr hN⟩,
          hbot' _, hst', hds'⟩, ?_, ?_, by omega, ?_⟩, hmeas (hNp (by omega)) (by omega)⟩
    · show (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)).toNat = _
      rw [hX, List.length_append]
    · show (BinOp.apply .sub .W64 (g 4) (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33)
        (BitVec.ofNat 64 1)) (g 23))).toNat = _
      rw [sub_toNat (by omega), hX, hn4]; omega
    · show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat = _
      rw [h26', List.length_append]; rfl
  · -- the last push, two entries or more: the merge loop
    have h2 : (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 2))) = true := hc.1
    have hc1 : (!(CmpOp.apply .ult .W64 (g 4) (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33)
        (BitVec.ofNat 64 1)) (g 23))) && !(CmpOp.apply .eq .W64 (g 4) (BinOp.apply .add .W64
        (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)))) = false := hc.2.1
    rw [gt_iff, hX, hn4, decide_eq_false_iff_not] at hc1
    rw [ult_toNat, h26'] at h2
    simp only [BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    have hc3 : (!(CmpOp.apply .ult .W64 (g 4) (g 23)) && !(CmpOp.apply .eq .W64 (g 4) (g 23))) = true :=
      hc.2.2.1
    rw [gt_iff, h23, hn4, decide_eq_true_eq] at hc3
    refine ⟨_, leaf0b hb hS hA frameCut_ps frameCut_mh rfl rfl rfl rfl (by decide) hm hpc okPsMh e17 e18
      (fun q hq => ?_)
      ⟨hmg, (by show (BitVec.ofNat 64 0).toNat ≤ 64; decide), hend hm okPsMh wPs_push.2.1 (by omega)
        ⟨fun _ => rfl, by simp [hst.1]; omega⟩⟩, hmeas (hNp (by omega)) (by omega)⟩
    simp only [mh, mcut, List.mem_singleton] at hq
    subst hq
    show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat < 67
    omega
  · -- the last push, the stack one entry long: the push again
    have h2 : (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 2))) = false := hc.1
    have hc1 : (!(CmpOp.apply .ult .W64 (g 4) (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33)
        (BitVec.ofNat 64 1)) (g 23))) && !(CmpOp.apply .eq .W64 (g 4) (BinOp.apply .add .W64
        (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)))) = false := hc.2.1
    rw [gt_iff, hX, hn4, decide_eq_false_iff_not] at hc1
    rw [ult_toNat, h26'] at h2
    simp only [BitVec.toNat_ofNat, Bool.not_eq_false', decide_eq_true_eq] at h2
    have hc3 : (!(CmpOp.apply .ult .W64 (g 4) (g 23)) && !(CmpOp.apply .eq .W64 (g 4) (g 23))) = true :=
      hc.2.2.1
    rw [gt_iff, h23, hn4, decide_eq_true_eq] at hc3
    refine ⟨_, leaf0b hb hS hA frameCut_ps frameCut_ps rfl rfl rfl rfl (by decide) hm hpc okPsPs e17 e18
      (fun q hq => ?_)
      ⟨hmg, (by show (BitVec.ofNat 64 0).toNat ≤ 64; decide), hend hm okPsPs wPs_push.2.2.1 (by omega)
        ⟨fun _ => rfl, .inl (by rw [List.length_append, hst.1, List.length_singleton]; omega)⟩⟩,
      hmeas (hNp (by omega)) (by omega)⟩
    simp only [ps, mcut, List.mem_singleton] at hq
    subst hq
    show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat < 66
    omega
  · -- no next run, the run sorted: the return
    have hc2 : (!(CmpOp.apply .ult .W64 (g 4) (g 23)) && !(CmpOp.apply .eq .W64 (g 4) (g 23))) = false :=
      hc.2.1
    rw [gt_iff, h23, hn4, decide_eq_false_iff_not] at hc2
    have hN0 : N = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hR0 : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv' := (hleaf hm (by
      have := okPsRet; simp only [exitOk, Bool.and_eq_true] at this
      rw [show writable ps = [(0, 0, F)] from rfl]; exact this.2) wPs_push.2.2.2.1).1
    rw [hN0, hR0, List.append_nil, List.append_nil] at hv'
    exact ret_post hb hS hA frameCut_ps hm hpc okPsRet hv' (by simpa [hN0, hR0] using hperm)
  · -- no next run, the run unsorted: the final `quicksort`
    have heven : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 25) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0))) = false := hc.1
    have hc2 : (!(CmpOp.apply .ult .W64 (g 4) (g 23)) && !(CmpOp.apply .eq .W64 (g 4) (g 23))) = false :=
      hc.2.1
    rw [and1_eq] at heven
    rw [gt_iff, h23, hn4, decide_eq_false_iff_not] at hc2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at heven
    have hN0 : N = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hR0 : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨-, hrun⟩ := end_run hl (by rw [hN0, hR0]; rfl) hlast (hN49 hN0) hpos
    obtain ⟨hWk, hlazy⟩ := hrun.2 heven
    obtain ⟨hrsp, hcs, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hw⟩ := wPs_out
    have hpW : W.Perm xs := by simpa [hN0, hR0] using hperm
    have hv' := Kit.v_leaf hb hS hA frameCut_ps rfl hm (by exact hw)
      hlen hv
    rw [hN0, hR0, List.append_nil, List.append_nil] at hv'
    refine (tail_post hb hS (hqs hlazy) hA frameCut_ps rfl hm hpc hrsp hcs hw hv' hpW
      (by show s.data.regs.get64 .rdi = _; rw [hm.regs .rdi _ hrdi]; exact hA.fixed.regs .rdi)
      (by show s.data.regs.get64 .rsi = _; rw [hm.regs .rsi _ hrsi]; exact hA.fixed.regs .rsi)
      (by show s.data.regs.get64 .rdx = _; rw [hm.regs .rdx _ hrdx]; exact hA.fixed.regs .rdx)
      (by show s.data.regs.get64 .rcx = _; rw [hm.regs .rcx _ hrcx]; exact hA.fixed.regs .rcx)
      (by
        show (s.data.regs.get64 .r8).toNat % 2 ^ 32 ≤ L
        rw [hm.regs .r8 _ hr8]
        exact le_trans (limOf_le28 (E := ps.envAt k g st.data) (n := .var 4) hn4 h14) hL)
      (by show s.data.regs.get64 .r9 = _; rw [hm.regs .r9 _ hr9]; rfl) h14
      (by rw [← hpW.length_eq]; exact hWk)).mono fun _ h => .inr (.inr (.inr h))

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
