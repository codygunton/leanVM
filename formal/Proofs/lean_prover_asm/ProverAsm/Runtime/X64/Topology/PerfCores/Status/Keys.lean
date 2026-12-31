module

public import ProverAsm.Runtime.X64.Topology.RandomKeys
public import ProverAsm.Runtime.X64.Topology.Stops
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverAsm.Statement.Runtime.Setup
public meta import Bridge.ProverAsm.Statement.Runtime.Setup
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.PerfCores.Segments
public import ProverAsm.Runtime.X64.Topology.PerfCores.Status.Lines
import all Kraken.X64.Semantics

/-!
# `perf_cores`: the keys of the hash set, and the CPU list's text

Directives `834` to `871`: the thread's `KEYS` are read, or drawn if it has none (`2682`); the first is stored back, one
greater. The empty set and its keys go into the frame, the line after its key is trimmed, and an empty `Vec` is set up.
`key_seg` is the segment `key` of `PerfCores/Segments.lean`, from `684`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.Status

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff scratch_iff not_isNone_of_isSome)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- **The line's text after the key**: `c` bytes, `18` after R13. -/
structure Rest [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk)
    (m0 : MachineData) (B cnt cap : BitVec 64) (p c : Nat) (m : MachineData) : Prop where
  cr : ∃ σ, Cr rt S σ0 tb R m0 8 σ (bufBlk B cap.toNat) (stW B cnt cap) m
  r13 : reg m .r13 = B + BitVec.ofNat 64 p
  r12 : (reg m .r12).toNat = c + 18
  le : p + 18 + c ≤ cap.toNat
  txt : StrAt m.dmem (B + BitVec.ofNat 64 (p + 18)) c

end

set_option Elab.async false

sym_walk w834 := run code jumpTargets [] 834 frameS
sym_walk w836 := run code jumpTargets [841] 836 (wst [840, 24] [1] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg .rax) (.label keysDtpoffLabel), 1, 0),
    (.bin .add .W64 (.reg .rax) (.bin .add .W64 (.label keysDtpoffLabel) (.lit 16)), 1, 16)] [])
sym_walk w2682 := run code jumpTargets [841] 2682 (wst [840, 24] [] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [] [])
sym_walk w841 := run code jumpTargets [] 841
  (wst [840, 8, 32] [2] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [(topoEmptySet, 2)] [] [] [])
sym_walk w855 := run code jumpTargets [871] 855 (wst [840, 8, 8, 8, 8] [1, 2, 3, 4] [(.rsp, .ptr 0 8)]
  [(".LCPI584_13", 1), (".LCPI584_14", 2), (".LCPI584_15", 3), (".LCPI584_16", 4)] [] [] [])

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk}
  {m0 m m1 : MachineData} {ex ex' : List (Nat × BitVec 64)} {B cnt cap : BitVec 64} {p c : Nat} {q : BitVec 64}

/-! ## `KEYS` -/

/-- `KEYS` is no memory of the runtime's or of the function's blocks, and off its stack. -/
theorem _root_.ProverAsm.Runtime.Topo.PerfCores.Ent.keys_off (he : Ent rt S σ0 tb m0)
    (hq : InRange (hashKeysCell tb) keysBytes q) : ¬ Zone σ0 [] m0 q ∧ ¬ scratchRet m0 S q ∧ ¬ Stat q := by
  obtain ⟨h1, -, -, h4, -⟩ := he.keys
  obtain ⟨g1, g2, -, g5⟩ := h4 q hq
  obtain ⟨i, hi, hqi⟩ := inRange_off hq
  have h9 : (m0.dmem.get? q).isSome := hqi ▸ h1 i hi
  exact ⟨fun h ↦ h.elim g2 fun h ↦ h.elim (not_isNone_of_isSome h9) not_inBlks_nil, g1, fun ⟨r, hr, hr'⟩ ↦
    g5 r (List.mem_append_left _ (List.mem_append_left _ hr)) hr'⟩

/-- `KEYS`, as a walk's range. -/
theorem _root_.ProverAsm.Runtime.Topo.PerfCores.Ent.keys_win (he : Ent rt S σ0 tb m0) (hk : KeptOff (Zone σ0 [] m0) m0.dmem m.dmem)
    {n : Nat} (h0 : 0 < n) (hn : n ≤ keysBytes) : Win S m0 m (hashKeysCell tb, n) := by
  obtain ⟨h1, h2, -⟩ := he.keys
  exact ⟨h0, fun i hi ↦ hk _ (he.keys_off (inRange_at h2 (Nat.lt_of_lt_of_le hi hn))).1 (h1 i (Nat.lt_of_lt_of_le hi hn)), Nat.le_trans (Nat.add_le_add_left hn _) h2,
    fun i hi ↦ (he.keys_off (inRange_at h2 (Nat.lt_of_lt_of_le hi hn))).2.1⟩

/-- **The state byte**: if it says that the keys are drawn, it said so at the entry's. -/
theorem _root_.ProverAsm.Runtime.Topo.PerfCores.Ent.keys_state (he : Ent rt S σ0 tb m0)
    (hB : Body rt σ0 [] (WrC S tb m0) R m0 σ L m) (h : WordAt m0.dmem (hashKeysCell tb + 16#64) 1 1) :
    WordAt m.dmem (hashKeysCell tb + 16#64) 1 1 := by
  have h2 := he.keys.2.1
  have hin : ∀ i < 1, InRange (hashKeysCell tb) keysBytes (hashKeysCell tb + 16#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
    exact inRange_at h2 (show 16 + i < 24 by omega)
  refine hB.word h (fun i hi ↦ (he.keys_off (hin i hi)).1) fun i hi hw ↦ ?_
  have hq := hin i hi
  obtain ⟨g1, g2, -⟩ := he.keys_off hq
  obtain ⟨-, -, -, h4, -⟩ := he.keys
  obtain ⟨-, -, -, g5⟩ := h4 _ hq
  rcases hw with hw | hw | hw | hw | ⟨hw, -⟩
  · refine g2 ?_
    rw [scratch_iff he.stk.1] at hw
    rw [scratchRet_iff he.stk.1 he.stk.2.1]
    omega
  · exact g5 _ (List.mem_append_left _ osf_mem) hw
  · obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw
    unfold InRange at hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel] at hw
    exact absurd hw (by decide)
  · exact (he.std.2.2 _ ⟨_, statx_std, hw⟩).2.2 (.inl hq)
  · exact hw h

/-- **A walk that writes its frame and `KEYS`** leaves the function's blocks as they are. -/
theorem _root_.ProverAsm.Runtime.Topo.PerfCores.CrLeaf.keepsK [Host] {k n : Nat} {Rs : List Blk} {ret : BitVec 64}
    {lf : Leaf} {st : MachineState} {d : Nat}
    (h : CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 [(hashKeysCell tb, n)] Rs m ret) k lf st) (hn : n ≤ keysBytes)
    (he : Ent rt S σ0 tb m0) (hC : Cr rt S σ0 tb R m0 d σ L ex m) : Same L m st.data := fun b hb q hq ↦ by
  have hz := hC.body.zone q ⟨b, hb, hq⟩
  refine h.off _ (fun hs ↦ zone_off_stack he.pre no_blk hs hz) fun j w hw hj hp ↦ ?_
  cases j with
  | zero =>
    have hw : some (hashKeysCell tb, n) = some w := hw
    obtain rfl := Option.some.inj hw
    exact (he.keys_off (Nat.lt_of_lt_of_le hp hn)).1 hz
  | succ j =>
    refine hj ?_
    show j + 1 + 1 ∈ List.range' 2 Rs.length
    have h1 : j + 2 < ((HashSet.fr fsz m0, fsz + 8) :: (hashKeysCell tb, n) :: Rs).length :=
      (List.getElem?_eq_some_iff.mp hw).1
    rw [List.length_cons, List.length_cons] at h1
    rw [List.mem_range'_1]
    omega

/-! ## The text -/

/-- The text after a stretch that keeps the block. -/
theorem Rest.next {σ1 : RtState} {m2 : MachineData} (h : Rest rt S σ0 tb R m0 B cnt cap p c m)
    (hs : Same (bufBlk B cap.toNat) m m2)
    (hC : Cr rt S σ0 tb R m0 8 σ1 (bufBlk B cap.toNat) (stW B cnt cap) m2) (h13 : reg m2 .r13 = reg m .r13)
    (h12 : reg m2 .r12 = reg m .r12) : Rest rt S σ0 tb R m0 B cnt cap p c m2 := by
  obtain ⟨⟨σ, hC0⟩, a, b, hle, d⟩ := h
  have hrd := hC0.blkRd (buf_mem (by omega))
  refine ⟨⟨σ1, hC⟩, h13.trans a, by rw [h12]; exact b, hle, strAt_agr d fun i hi ↦ ?_⟩
  rw [addr_add]
  exact hs _ (buf_mem (by omega)) _ (inRange_at hrd.2 (by omega))

omit [Kraken.Labels] in
/-- `Same`, one stretch after the other. -/
theorem same_trans {m2 : MachineData} (h : Same L m m1) (h' : Same L m1 m2) : Same L m m2 := fun b hb q hq ↦
  (h' b hb q hq).trans (h b hb q hq)

/-- A walk that writes its frame only. -/
theorem _root_.ProverAsm.Runtime.Topo.PerfCores.CrLeaf.same [Host] {k d : Nat} {Rs : List Blk} {ret : BitVec 64}
    {lf : Leaf} {st : MachineState} (h : CrLeaf rt S σ0 tb R m0 σ L ex' (cenv m0 [] Rs m ret) k lf st)
    (he : Ent rt S σ0 tb m0) (hC : Cr rt S σ0 tb R m0 d σ L ex m) : Same L m st.data := fun b hb q hq ↦ by
  obtain ⟨i, hi, rfl⟩ := inRange_off hq
  exact h.keeps he hC hb i hi

omit [Kraken.Labels] in
/-- The kept words' offsets with the set's. -/
theorem lw_miss {sp cnt sc c0 c1 c2 c3 k0 k1 : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (h : missOk ([56, 64, 104, 328, 336, 344, 352, 360, 368] ++ pu.map (·.2) ++ [fsz]) lim = true) :
    missOk (kept (listW sp cnt sc c0 c1 c2 c3 k0 k1)) lim = true := h

omit [Kraken.Labels] in
theorem lw_keep {sp cnt sc c0 c1 c2 c3 k0 k1 : BitVec 64} : keptOk (listW sp cnt sc c0 c1 c2 c3 k0 k1) = true := by
  show (([56, 64, 104, 328, 336, 344, 352, 360, 368] : List Nat) ++ pu.map (fun q : Reg64 × Nat ↦ q.2) ++ [fsz]).all
    (fun o ↦ decide (8 ≤ o) && decide (o ≤ fsz)) = true
  decide +kernel

/-- A word of `n` bytes, as a walk loads it. -/
theorem load_at {env : Env} {r off n v : Nat} {a : BitVec 64} (ha : env.base r = a)
    (h : WordAt env.mem0 (a + BitVec.ofNat 64 off) n v) : (Sym.load r off n).eval env = BitVec.ofNat 64 v :=
  load_word (congrArg (· + BitVec.ofNat 64 off) ha) h

/-- A register stored in the frame. -/
theorem word8 {env : Env} {S1 : SState} (hm : Match env S1 m) {o : Nat} {v : Sym}
    (hb : env.regions[0]? = some (HashSet.fr fsz m0, 840)) (ho : o + 8 ≤ 840)
    (hw : ∀ i < 8, findWrite 0 (o + i) S1.mem = some (v, i)) {x : BitVec 64} (hx : v.eval env = x) :
    WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 8 x.toNat := by
  rw [← hx]
  exact word_written hm hb ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))

end

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData}
  {B cnt cap : BitVec 64} {p c : Nat} {st : MachineState}

/-- **The thread's `KEYS`**, from `834`: at `841` their address is in RBX. -/
theorem at834 (hp : NativeRustcX64.Placed code k) (ht : TlsGetAddrSpec rt S' tb) (hplt : PltJmp "__tls_get_addr")
    (hh : RandomKeysSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h : Rest rt S σ0 tb R m0 B cnt cap p c st.data) (hpc : st.pc = Host.addrOf (k + 834)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 841) ∧ reg st'.data .rbx = hashKeysCell tb ∧
      Rest rt S σ0 tb R m0 B cnt cap p c st'.data) ∨ TopoStop st') st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨σ, hC⟩ := h.cr
  refine Cr.step0 (j := 836) (ex' := stW B cnt cap) hp w834 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) (st_miss (by decide +kernel)) ⟨fun s1 h1 ↦ ?_, trivial⟩
  refine Eventually.bind ((h1.cr 0 rfl).tls ht hplt he hS h1.pc (h1.hm.regs .rdi _ rfl) st_keep)
    fun s2 ⟨⟨g1, σ2, hC2⟩, g2, g3, g4⟩ ↦ ?_
  have r2 : Rest rt S σ0 tb R m0 B cnt cap p c s2.data := h.next (same_trans (h1.same he hC) g3) hC2
    ((g2 .r13 rfl).trans (h1.hm.regs .r13 _ rfl)) ((g2 .r12 rfl).trans (h1.hm.regs .r12 _ rfl))
  have hb1 : ∀ {ret : BitVec 64}, (cenv m0 [] [(hashKeysCell tb, 24)] s2.data ret).base 1 = hashKeysCell tb := fun {_} ↦
    Env.base_eq (n := 24) rfl
  have a1 : ∀ {ret : BitVec 64}, (Sym.bin .add .W64 (.reg .rax) (.label keysDtpoffLabel)).eval
      (cenv m0 [] [(hashKeysCell tb, 24)] s2.data ret) = hashKeysCell tb := fun {_} ↦
    add64.trans (congrArg (· + (Kraken.label! keysDtpoffLabel).toBitVec) g4)
  have a2 : ∀ {ret : BitVec 64}, (Sym.bin .add .W64 (.reg .rax) (.bin .add .W64 (.label keysDtpoffLabel)
      (.lit 16))).eval (cenv m0 [] [(hashKeysCell tb, 24)] s2.data ret) = hashKeysCell tb + BitVec.ofInt 64 16 := fun {_} ↦ by
    rw [add64, add64, ← BitVec.add_assoc]
    exact congrArg (fun x ↦ x + (Kraken.label! keysDtpoffLabel).toBitVec + BitVec.ofNat 64 16) g4
  refine Cr.step (j := 2682) (ex' := stW B cnt cap) hp w836 he hS1 hC2 [] [(hashKeysCell tb, 24)] g1 (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact he.keys_win hC2.body.kept (by decide) (Nat.le_refl 24)) .nil
    (fun _ h ↦ nomatch h) ⟨hC2.fr.rsp, trivial⟩ trivial (fun _ h ↦ nomatch h)
    ⟨a1.trans (by rw [hb1]; exact (BitVec.add_zero _).symm), a2.trans (by rw [hb1]), trivial⟩ trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) (st_miss (by decide +kernel)) (fun _ h ↦ nomatch h)
    ⟨fun s3 h3 ↦ ?_, fun s3 h3 ↦ ?_, trivial⟩
  · -- No keys: they are drawn.
    have hnk : NoKeys tb m0 := fun hw ↦ by
      have h5 : (Sym.load 1 16 1).eval (cenv m0 [] [(hashKeysCell tb, 24)] s2.data (Host.addrOf (k + 2682)).toBitVec) =
        BitVec.ofNat 64 1 := load_at hb1 (he.keys_state hC2.body hw)
      have h6 := not_true h3.hc.1
      rw [SBool.eval, h5] at h6
      exact absurd h6 (show ¬ CmpOp.apply .eq .W8 (BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = false by decide)
    have hC3 := h3.cr 0 rfl
    refine Eventually.bind (hC3.hrk hh he hS h3.pc hnk st_keep) fun s4 h4 ↦ ?_
    rcases h4 with ⟨⟨i1, σ4, hC4⟩, i2, i3⟩ | h4
    · have r4 := r2.next (same_trans (h3.same he hC2) i3) hC4 ((i2 .r13 rfl).trans (h3.hm.regs .r13 _ rfl))
        ((i2 .r12 rfl).trans (h3.hm.regs .r12 _ rfl))
      have hbx : reg s4.data .rbx = hashKeysCell tb := (i2 .rbx rfl).trans ((h3.hm.regs .rbx _ rfl).trans a1)
      have hb2 : ∀ {ret : BitVec 64}, (cenv m0 [(hashKeysCell tb, 24)] [] s4.data ret).base 1 = hashKeysCell tb :=
        fun {_} ↦ Env.base_eq (n := 24) rfl
      have hp0 : ∀ {ret : BitVec 64}, (Sym.ptr 1 0).eval (cenv m0 [(hashKeysCell tb, 24)] [] s4.data ret) = hashKeysCell tb :=
        fun {_} ↦ (congrArg (· + BitVec.ofInt 64 0) hb2).trans (BitVec.add_zero _)
      refine Cr.step (j := 0) (ex' := stW B cnt cap) hp w2682 he hS1 hC4 [(hashKeysCell tb, 24)] [] i1 (by decide +kernel)
        rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
          rw [List.append_nil, List.mem_singleton] at hr; subst hr
          exact he.keys_win hC4.body.kept (by decide) (Nat.le_refl 24)) (List.pairwise_singleton _ _)
        (fun _ _ _ h ↦ nomatch h) ⟨hC4.fr.rsp, hbx.trans hp0.symm, trivial⟩ trivial (fun _ h ↦ nomatch h) trivial
        trivial [(1, 8, 17)] (by decide +kernel) rfl (fun _ h ↦ h) (st_miss (by decide +kernel)) (fun w hw q hq ↦ by
          rw [List.mem_singleton] at hw; subst hw
          exact .inl ⟨.inr (.inr (.inr (.inr ⟨hnk, .inl hq⟩))), (he.keys_off hq).2.2⟩)
        ⟨fun s5 h5 ↦ ?_, trivial⟩
      exact .done _ (.inl ⟨h5.pc, (h5.hm.regs .rbx _ rfl).trans hp0,
        r4.next (h5.keepsK (Nat.le_refl 24) he hC4) (h5.cr 8 rfl) (h5.hm.regs .r13 _ rfl) (h5.hm.regs .r12 _ rfl)⟩)
    · exact .done _ (.inr h4)
  · exact .done _ (.inl ⟨h3.pc, (h3.hm.regs .rbx _ rfl).trans a1, r2.next (h3.same he hC2) (h3.cr 8 rfl)
      (h3.hm.regs .r13 _ rfl) (h3.hm.regs .r12 _ rfl)⟩)

/-- **The set and the text**, from `841`: at `855` the set is empty, and the trimmed text is in RAX and RDX. -/
theorem at841 (hp : NativeRustcX64.Placed code k) (htr : TrimSpec trimParallelLabel rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (h : Rest rt S σ0 tb R m0 B cnt cap p c st.data) (hbx : reg st.data .rbx = hashKeysCell tb)
    (hpc : st.pc = Host.addrOf (k + 841)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c0 k0 k1, Back rt S k σ0 tb R m0 (listW B cnt cap c0 0#64 0#64 0#64 k0 k1)
      855 (bufBlk B cap.toNat) st' ∧ ∃ o, reg st'.data .rax = B + BitVec.ofNat 64 o ∧
        o + (reg st'.data .rdx).toNat ≤ cap.toNat) ∨ TopoStop st') st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨σ, hC⟩ := h.cr
  have hle := h.le
  have hcap := cap.isLt
  have hset : ((Kraken.label! topoEmptySet).toBitVec, 32) ∈ topoImageReads := own_img (by decide +kernel)
  let E := cenv m0 [(hashKeysCell tb, 8)] [((Kraken.label! topoEmptySet).toBitVec, 32)] st.data
    (Host.addrOf (k + 855)).toBitVec
  have hb1 : E.base 1 = hashKeysCell tb := Env.base_eq (n := 8) rfl
  have hb2 : E.base 2 = (Kraken.label! topoEmptySet).toBitVec := Env.base_eq (n := 32) rfl
  have hp0 : (Sym.ptr 1 0).eval E = hashKeysCell tb :=
    (congrArg (· + BitVec.ofInt 64 0) hb1).trans (BitVec.add_zero _)
  -- The empty set's words after its address are `0`.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hes, -⟩ := he.img
  have z : ∀ i < 3, (Sym.load 2 (8 * (i + 1)) 8).eval E = 0#64 := fun i hi ↦
    load_at hb2 (he.img_word hC.body hset (show 8 * (i + 1) + 8 ≤ 32 by omega) (hes i hi))
  have hap : Apart (hashKeysCell tb) 8 (Kraken.label! topoEmptySet).toBitVec 32 := by
    have hw := he.img.1 _ hset
    have hk2 := he.keys.2.1
    refine apart_of_off (by decide) (by decide) (Nat.le_trans (Nat.add_le_add_left (by decide) _) hk2) hw.2.1
      fun i hi hq ↦ (hw.2.2 _ hq).2.2.2 ⟨_, mem_keys, inRange_at hk2 (Nat.lt_of_lt_of_le hi (show 8 ≤ keysBytes by decide))⟩
  refine Cr.step (j := 855) (ex' := stW B cnt cap) hp w841 he hS1 hC [(hashKeysCell tb, 8)]
    [((Kraken.label! topoEmptySet).toBitVec, 32)] hpc (by decide +kernel) rfl ⟨rfl, rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.singleton_append, List.mem_cons, List.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact he.keys_win hC.body.kept (by decide) (by decide)
      · exact he.img_win hC.body.kept hset (Nat.succ_pos 31)) (List.pairwise_singleton _ _)
    (fun w hw r hr ↦ by
      rw [List.mem_singleton] at hw hr
      subst hw hr
      exact hap) ⟨hC.fr.rsp, hbx.trans hp0.symm, trivial⟩ ⟨hb2, trivial⟩ (fun _ h ↦ nomatch h) trivial trivial
    [(0, 0, 8), (0, 328, 376), (1, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) (st_miss (by decide +kernel))
    (fun w hw q hq ↦ by
      rw [List.mem_singleton] at hw; subst hw
      exact .inl ⟨.inr (.inr (.inl hq)), (he.keys_off (Nat.lt_of_lt_of_le hq (show 8 ≤ 24 by decide))).2.2⟩)
    ⟨fun s1 h1 ↦ ?_, trivial⟩
  have hC1 := h1.cr 0 rfl
  have hs1 := h1.keepsK (by decide) he hC
  have w0 := word8 (m0 := m0) h1.hm (o := 328) (v := .load 2 0 8) rfl (by decide) (by decide +kernel) rfl
  have w1 := word8 (m0 := m0) h1.hm (o := 336) (v := .load 2 8 8) rfl (by decide) (by decide +kernel) (z 0 (by decide))
  have w2 := word8 (m0 := m0) h1.hm (o := 344) (v := .load 2 16 8) rfl (by decide) (by decide +kernel) (z 1 (by decide))
  have w3 := word8 (m0 := m0) h1.hm (o := 352) (v := .load 2 24 8) rfl (by decide) (by decide +kernel) (z 2 (by decide))
  have w4 := word8 (m0 := m0) h1.hm (o := 360) (v := .reg .rax) rfl (by decide) (by decide +kernel) rfl
  have w5 := word8 (m0 := m0) h1.hm (o := 368) (v := .reg .rdx) rfl (by decide) (by decide +kernel) rfl
  have hC1 := hC1.withFr (((((((hC1.fr.add w5).add w4).add w3).add w2).add w1).add w0).sub
    (ex' := listW B cnt cap ((Sym.load 2 0 8).eval E) 0#64 0#64 0#64 (reg st.data .rax) (reg st.data .rdx))
    fun x hx ↦ by
      simp only [listW, stW, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  have edi : reg s1.data .rdi = B + BitVec.ofNat 64 (p + 18) := by
    refine (h1.hm.regs .rdi _ rfl).trans (add64.trans ?_)
    show BitVec.ofNat 64 18 + reg st.data .r13 = _
    rw [h.r13, BitVec.add_comm, addr_add]
  have esi : (reg s1.data .rsi).toNat = c := by
    have h2 := h.r12
    refine (congrArg BitVec.toNat ((h1.hm.regs .rsi _ rfl).trans add64)).trans ?_
    show (BitVec.ofNat 64 18446744073709551598 + reg st.data .r12).toNat = c
    rw [BitVec.add_comm, nneg (j := 18) (by decide) (by decide) (by omega), h2]
    omega
  have hrd := hC.blkRd (buf_mem (by omega))
  have htx : StrAt s1.data.dmem (B + BitVec.ofNat 64 (p + 18)) c := strAt_agr h.txt fun i hi ↦ by
    rw [addr_add]
    exact hs1 _ (buf_mem (by omega)) _ (inRange_at hrd.2 (by omega))
  exact (hC1.trim htr he hS h1.pc (buf_mem (by omega)) hle edi esi htx lw_keep).mono fun s2 h2 ↦
    h2.imp (fun ⟨g1, i, g2, g3⟩ ↦ ⟨_, _, _, g1, p + 18 + i, g2, by omega⟩) id

/-- **The empty `Vec`**, from `855`: the CPU list's start. -/
theorem at855 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {c0 k0 k1 : BitVec 64} {o : Nat}
    (h : Back rt S k σ0 tb R m0 (listW B cnt cap c0 0#64 0#64 0#64 k0 k1) 855 (bufBlk B cap.toNat) st)
    (hax : reg st.data .rax = B + BitVec.ofNat 64 o) (hle : o + (reg st.data .rdx).toNat ≤ cap.toNat) :
    Eventually (step1 Host.exe) (AtPart rt S k σ0 tb R m0 (listW B cnt cap c0 0#64 0#64 0#64 k0 k1)
      (bufBlk B cap.toNat) (reg st.data .rax) (reg st.data .rdx).toNat 0) st := by
  obtain ⟨hpc, σ, hC⟩ := h
  have hcap := cap.isLt
  have win : ∀ {l : Label}, (l, 8) ∈ topoImageOwn → Win S m0 st.data ((Kraken.label! l).toBitVec, 8) := fun hl ↦
    he.img_win hC.body.kept (own_img hl) (Nat.succ_pos 7)
  refine Cr.step (j := 0) (ex' := listW B cnt cap c0 0#64 0#64 0#64 k0 k1) hp w855 he hS hC []
    [((Kraken.label! ".LCPI584_13").toBitVec, 8), ((Kraken.label! ".LCPI584_14").toBitVec, 8),
      ((Kraken.label! ".LCPI584_15").toBitVec, 8), ((Kraken.label! ".LCPI584_16").toBitVec, 8)] hpc (by decide +kernel)
    rfl ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ (fun r hr ↦ by
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact win (by decide +kernel)) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩
    ⟨Env.base_eq (n := 8) rfl, Env.base_eq (n := 8) rfl, Env.base_eq (n := 8) rfl, Env.base_eq (n := 8) rfl, trivial⟩
    (fun _ h ↦ nomatch h) trivial trivial [(0, 72, 96), (0, 152, 184), (0, 200, 232), (0, 248, 280), (0, 744, 776)]
    (by decide +kernel) rfl (fun _ h ↦ h) (lw_miss (by decide +kernel)) (fun _ h ↦ nomatch h)
    ⟨fun s1 h1 ↦ ?_, trivial⟩
  have hC1 := h1.cr 8 rfl
  have esi : reg s1.data .rsi = 0#64 := h1.hm.regs .rsi _ rfl
  have w0 := word8 (m0 := m0) h1.hm (o := 72) (v := .lit 0) (x := 0#64) rfl (by decide) (by decide +kernel) rfl
  have w1 := word8 (m0 := m0) h1.hm (o := 80) (v := .lit 8) (x := 8#64) rfl (by decide) (by decide +kernel) rfl
  have w2 := word8 (m0 := m0) h1.hm (o := 88) (v := .lit 0) (x := 0#64) rfl (by decide) (by decide +kernel) rfl
  refine .done _ ⟨h1.pc, Nat.zero_le _, congrArg BitVec.toNat (h1.hm.regs .rcx _ rfl),
    congrArg BitVec.toNat (h1.hm.regs .r12 _ rfl), h1.hm.regs .rax _ rfl, 0#64, 8#64, ⟨σ, ?_⟩,
    congrArg BitVec.toNat (h1.hm.regs .r15 _ rfl), h1.hm.regs .rdi _ rfl, Nat.le_of_eq (congrArg BitVec.toNat esi), ?_, fun i hi ↦ ?_⟩
  · rw [esi, show wordsBlk 8#64 (0#64 : BitVec 64).toNat = [] from ite_eq_left rfl]
    exact hC1.withFr (((hC1.fr.add w1).add w0).add w2)
  · by_cases h0 : (reg st.data .rdx).toNat = 0
    · rw [h0]
      exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), Nat.le_of_lt (BitVec.isLt _)⟩
    · rw [hax]
      exact (hC1.blkRd (buf_mem (by omega))).sub hle (by omega)
  · rw [hax, addr_add]
    exact ⟨_, buf_mem (by omega), inRange_at (hC1.blkRd (buf_mem (by omega))).2 (by omega)⟩

end

/-- **The segment `key`**: from the status read, to the CPU list's start, to `1395` if no line has the key, or to a
stop. -/
theorem key_seg [Host] {rt : Runtime} {S S' k : Nat} {tb : BitVec 64} (hp : NativeRustcX64.Placed code k) (hdf : DfKept)
    (hb : BcmpSpec S') (ht : TlsGetAddrSpec rt S' tb) (hplt : PltJmp "__tls_get_addr")
    (hh : RandomKeysSpec rt S') (htr : TrimSpec trimParallelLabel rt S') (hS : fsz + S' ≤ S) :
    Seg rt S tb (fun σ0 R m0 ↦ StatusIn rt S k σ0 tb R m0) (fun σ0 R m0 ↦ KeyEnd rt S k σ0 tb R m0) := by
  rintro σ0 R m0 he - st ⟨B, cap, cnt, ⟨hpc, σ, hC⟩, hcnt, hsi, hle, hbx, hax, htx⟩
  have hS1 : fsz ≤ S := by omega
  refine Eventually.bind (lines_run hp hdf hb he hS (n := (reg st.data .rbp).toNat) (p := 0)
    ⟨⟨⟨σ, hC⟩, hle, htx, rfl⟩, Nat.zero_le _, .inl rfl, hsi, congrArg BitVec.toNat hax, congrArg BitVec.toNat hbx⟩ hpc)
    fun s1 h1 ↦ ?_
  rcases h1 with ⟨g1, g2, g3⟩ | ⟨g1, g2, p, c, g3, g4, g5, g6, g7⟩
  · exact .done _ (.inr (.inl ⟨B, cap, cnt, ⟨g1, g2⟩, hcnt, g3⟩))
  have hr : Rest rt S σ0 tb R m0 B cnt cap p (c - 18) s1.data := ⟨g2, g3, by omega, by omega, g7⟩
  refine Eventually.bind (at834 hp ht hplt hh he hS hr g1) fun s2 h2 ↦ ?_
  rcases h2 with ⟨i1, i2, i3⟩ | h2
  · refine Eventually.bind (at841 hp htr he hS i3 i2 i1) fun s3 h3 ↦ ?_
    rcases h3 with ⟨c0, k0, k1, j1, o, j2, j3⟩ | h3
    · exact (at855 hp he hS1 j1 j2 j3).mono fun s4 h4 ↦ .inl ⟨B, cap, cnt, c0, k0, k1, _, _, hcnt, h4⟩
    · exact .done _ (.inr (.inr h3))
  · exact .done _ (.inr (.inr h2))

#guard_axioms key_seg

end

end ProverAsm.Runtime.Topo.PerfCores.Status
