module

public import ProverAsm.Layout.X64.Build.Disp.Site3
public import ProverAsm.Layout.X64.Build.Disp.End
public import ProverAsm.Witness.X64.Tramp.Run.Job

/-!
# The dispatch D3 of the build: its job (x86-64)

`env3`: the environment of `witness::run`'s job in the build's frame. `RunIn`: what the build has made of it before
the
site: the closure's
words, the column (fresh), the inputs, the padding lanes when a task is past the inputs. `run_facts` (`RunOk`) is what
both paths need of it.
`run_jobAt` is what `Disp.site_run` asks of the job at `site3`: its claims' bytes, their run from the pool's one
contract (`run_dispatch`), and memory after it (`run_end`). `run_column`: the column after the dispatch.
-/

namespace ProverAsm.Layout.X64.Build.D3

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout (WordsHole)
open ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Witness.X64.Tramp.Run (RunEnv rdTables run_dispatch run_end runCalls)
open ProverAsm.Witness.X64.Lanes (tableAddr InTables)

@[expose] public section

/-- **The environment of `run`'s job in the build's frame at `F`**: `2 ^ nLog` instances, `12` rounds a segment, `50`
slots. -/
def env3 (F inp col pad : BitVec 64) (nInputs nLog padLen : Nat) : RunEnv where
  data := F + 928#64
  c := F + 1344#64
  w := F + 816#64
  dp := F + 304#64
  sl := F + 2192#64
  cp := F + 320#64
  pd := F + 848#64
  inp := inp
  col := col
  pad := pad
  written := (nInputs + 511) / 512
  depth := 12
  nInputs := nInputs
  n := 2 ^ nLog
  slots := 50
  padLen := padLen
  nBlocks := 2 ^ nLog / 512
  shape := ⟨nLog, 12⟩

/-- **What the build has made of the job before the site** at `s`: the environment's words, the column, whose bytes
the
fragment got from the runtime, the inputs, and, with a task past the inputs, the padding lanes. -/
structure RunIn [Kraken.Labels] (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData)
    (l : Nat → BitVec 64 × Nat) (fr : List (BitVec 64 × Nat)) (σ : RtState) (e : RunEnv) (s : MachineData) : Prop where
  words : ∀ w ∈ e.ws, WordAt s.dmem w.1 8 w.2
  tasks : (reg s .rbx).toNat = e.nBlocks
  colNoWrap : NoWrap e.col (8 * (e.slots * e.n))
  col : ∀ q, InRange e.col (8 * (e.slots * e.n)) q → JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ LooseF σ0 T sc fr m0 q
  inpNoWrap : NoWrap e.inp (200 * e.nInputs)
  inp : ∀ q, InRange e.inp (200 * e.nInputs) q → JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ ¬ InRange (rspOf m0) 2888 q
      ∧
    ¬ InRange e.col (8 * (e.slots * e.n)) q
  pad : e.written < e.nBlocks → e.padLen = 512 * e.slots ∧ NoWrap e.pad (8 * e.padLen) ∧
      Apart e.col (8 * (e.slots * e.n)) e.pad (8 * e.padLen) ∧
    ∀ q, InRange e.pad (8 * e.padLen) q → JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ LooseF σ0 T sc fr m0 q
  padNe : e.written < e.nBlocks → e.pad ≠ 0
  padIn : e.PadIn s.dmem

/-- **The facts of `run`'s job at `s`**: what does not depend on memory, the invariant, and that a dispatch may use
the
job's bytes. -/
structure RunOk [Kraken.Labels] (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData)
    (l : Nat → BitVec 64 × Nat) (σ : RtState) (S'' Sd : Nat) (e : RunEnv) (s : MachineData) : Prop where
  ok : e.Ok Sd (S'' + 1328)
  inv : e.Inv s.dmem
  cellOff : ∀ i < 8, ¬ InRange e.col (8 * (e.slots * e.n)) (cell + BitVec.ofNat 64 i) ∧
      ¬ e.Rd (cell + BitVec.ofNat 64 i)
  byte : ∀ q, e.J q → JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ ¬ FrW site3 (rspOf m0) q

end

section

/-- The offsets of the environment's words. -/
def offs : List Nat := [928, 1344, 816, 1352, 1360, 1368, 304, 1376, 1384, 320, 328, 336, 1392, 848, 856, 2192]

theorem offs_ok : ∀ o ∈ offs, o + 8 ≤ 2888 ∧ ∀ s ∈ site3.frW, o + 8 ≤ s.1 ∨ s.1 + s.2 ≤ o := by decide +kernel

theorem ws_offs {F inp col pad : BitVec 64} {nInputs nLog padLen : Nat} {w : BitVec 64 × Nat}
    (hw : w ∈ (env3 F inp col pad nInputs nLog padLen).ws) : ∃ o ∈ offs, w.1 = F + BitVec.ofNat 64 o := by
  simp only [RunEnv.ws, env3, runWords, slotsWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      BitVec.add_assoc] at hw
  rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
    exact ⟨_, by decide, rfl⟩

/-- The constants that `run`'s claims read are among the build's, with their alignments. -/
theorem rdTables_mem : ∀ t ∈ rdTables, (t.1, t.2.1) ∈ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
    [(ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes)] ∧ ProverAsm.Statement.tableAlign t.1 %
    t.2.2 = 0 := by
  decide +kernel

end

public section

variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs}
  {m0 s : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop} {q : BitVec 64}

omit [Host] in
/-- **A byte of the tables and constants**, at any point: one that a job may use, off the frame, not loose, as at the
start. -/
theorem rod_byte [Kraken.Labels] (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s) {r : BitVec 64 × Nat}
    (hr : r ∈ buildRod)
    (hm : Mapped m0.dmem r.1 r.2) (hq : InRange r.1 r.2 q) :
    JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ ¬ InRange (rspOf m0) 2888 q ∧ ¬ LooseF σ0 T sc fr m0 q ∧
        s.dmem.get? q = m0.dmem.get? q := by
  have hr' : r ∈ ProverAsm.Statement.vtableRegions buildVtables ++ ProverAsm.Statement.tlsIndexRegions
      [addrOf inTaskTlsIndexLabel] ++ buildRod :=
    List.mem_append_right _ hr
  have hb := back_byte h hS8 hr' hq
  have hs := back_scratch h hr' hq
  have ht := back_taken h hr' hq
  have hm' := BarFix.mapped hm hq
  have hx : ¬ TabB q := fun hin ↦ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨_, List.mem_cons_self, hin⟩
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ hr'), hq⟩
  have hl : ¬ LooseF σ0 T sc fr m0 q := by
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨b, hb', h1⟩)
    · exact hb.1.1 h1
    · exact unm_none h1 hm'
    · exact hs ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
    · exact ht ⟨b, P.sub b hb', h1⟩
  refine ⟨⟨P.kept q hl hm', hb.2, P.offRt hl (region_off h (List.mem_append_right _ hr') hq).2.2 hs, fun hx ↦
      hb.1.2.1 ?_⟩, fun hin ↦ hb.1.2.2.1
    (h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hin; omega)), hl,
    P.fixedAt hm' hb.1 ⟨fun hp ↦ hb.2 (.inl (.inl hp)), fun hl ↦ hb.2 (lateMem_bytes hl.1 hl.2)⟩ hs ht hx⟩
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
  omega

omit [Host] in
/-- **The constants that `run`'s claims read**, at any point. -/
theorem tables_at [Kraken.Labels] (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s) :
    ProverAsm.Witness.X64.Lanes.TablesIn s.dmem rdTables ∧ ∀ t ∈ rdTables, ∀ q, InRange (tableAddr t) t.2.1.length q →
      JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ ¬ InRange (rspOf m0) 2888 q ∧ ¬ LooseF σ0 T sc fr m0 q := by
  have key : ∀ t ∈ rdTables, ProverAsm.Statement.TableAt m0 S (t.1, t.2.1) ∧ (tableAddr t, t.2.1.length) ∈ buildRod :=
      fun t ht ↦ by
    have hx := (rdTables_mem t ht).1
    rcases List.mem_append.1 hx with hx | hx
    · have hl : (t.1, t.2.1) ∈ buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables
        ++ tableFillTables ++
          keccakPaddingTables := by
        rw [List.append_assoc (buildTables ++ blockLanesTables)]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
      exact ⟨h.tables _ (List.mem_append_left _ hl),
        List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 =>
            ((Kraken.label! t.1).toBitVec, t.2.length)) hl)⟩
    · have he := List.mem_singleton.1 hx
      refine ⟨h.tables _ (List.mem_append_right _ (he ▸ List.mem_singleton_self _)), List.mem_append_right _ ?_⟩
      have h1 : t.1 = ProverAsm.Statement.Keccak.rcLabel := congrArg Prod.fst he
      have h2 : t.2.1 = ProverAsm.Statement.Keccak.rcBytes := congrArg Prod.snd he
      rw [tableAddr, h1, h2, show ProverAsm.Statement.Keccak.rcBytes.length = 192 by decide +kernel]
      exact List.mem_cons_self
  refine ⟨fun t ht ↦ ?_, fun t ht q hq ↦ ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3, h4, -⟩, hr⟩ := key t ht
    refine ⟨fun i hi ↦ ?_, h4, Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero (rdTables_mem t ht).2).trans
        (Nat.dvd_of_mod_eq_zero h2))⟩
    rw [(rod_byte h hS8 P hr h3 (inR _ hi)).2.2.2]
    exact h1 i hi
  · obtain ⟨⟨-, h3, -⟩, hr⟩ := key t ht
    have := rod_byte h hS8 P hr h3 hq
    exact ⟨this.1, this.2.1, this.2.2.1⟩

omit [Host] in
/-- **The facts of `run`'s job**, with `Sd` bytes of stack a claim, of which the C library gets `S''`. -/
theorem run_facts [Kraken.Labels] {S'' Sd : Nat} (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s)
    {inp col pad : BitVec 64} {nInputs nLog padLen : Nat} (hn : 9 ≤ nLog)
    (R : RunIn S σ0 T pool wp cell sc m0 l fr σ (env3 (rspOf m0) inp col pad nInputs nLog padLen) s)
    (hS : S'' + 2728 ≤ Sd) (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S'' + 1328) {e : RunEnv}
    (he : e = env3 (rspOf m0) inp col pad nInputs nLog padLen) : RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s := by
  have hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  obtain ⟨htab, htb⟩ := tables_at h hS8 P
  have hws : ∀ w ∈ e.ws, ∃ o ∈ offs, w.1 = rspOf m0 + BitVec.ofNat 64 o := fun w hw ↦ ws_offs (he ▸ hw)
  have hwF : ∀ w ∈ e.ws, ∀ q, InRange w.1 8 q → InRange (rspOf m0) 2888 q := fun w hw q hq ↦ by
    obtain ⟨o, ho, hw⟩ := hws w hw
    exact BarFix.sub (hw ▸ hq) (offs_ok o ho).1 (by decide)
  have loF : ∀ {q}, LooseF σ0 T sc fr m0 q → ¬ InRange (rspOf m0) 2888 q := fun {q} hl hq ↦
    (frame_firm h hS8 (.inl (h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hq; omega)))).2 (loose_mono P.sub hl)
  rw [← he] at R
  have hn512 : e.n = 512 * e.nBlocks := by
    subst he
    exact (Nat.mul_div_cancel' (Nat.pow_dvd_pow 2 hn : 2 ^ 9 ∣ 2 ^ nLog)).symm
  have hnw : ∀ {o n : Nat}, o + n ≤ 2888 → 0 < n → NoWrap (rspOf m0 + BitVec.ofNat 64 o) n := fun {o n} ho h0 ↦ by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hok : e.Ok Sd (S'' + 1328) := by
    refine ⟨by omega, hlin, fun w hw ↦ ?_, ?_, ?_, ?_, hn512, R.colNoWrap, ?_, fun hw ↦ ?_, R.padNe, R.inpNoWrap,
        fun q hq ↦
        (R.inp q hq).2.2,
      fun q ⟨t, ht, hq⟩ hc ↦ (htb t ht q hq).2.2 (R.col q hc).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨o, ho, hw⟩ := hws w hw
      rw [hw]
      exact hnw (offs_ok o ho).1 (by decide)
    · subst he; exact hnw (by decide) (by decide)
    · subst he; exact hnw (by decide) (by decide)
    · subst he; exact hnw (by decide) (by decide)
    · subst he; exact (by decide : 0 < 50)
    · exact ⟨(R.pad hw).1, (R.pad hw).2.1, (R.pad hw).2.2.1⟩
    · subst he; exact ⟨hn, (by decide : 0 < 12), (by decide : 12 ∣ 24)⟩
    · subst he; exact (by decide : 50 = 25 * (24 / 12))
    all_goals subst he; rfl
  have hsz : (ProverAsm.Runtime.colBuf e.col e.slots e.nBlocks).size = 8 * (e.slots * e.n) :=
    ProverAsm.Witness.X64.Tramp.Run.colBuf_size hn512
  have hpadB : ∀ q, InRange e.pad (8 * e.padWords) q → JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ LooseF σ0 T sc fr m0
      q := fun q hq ↦ by
    unfold RunEnv.padWords at hq
    split at hq
    · rename_i hw
      exact (R.pad hw).2.2.2 q hq
    · exact absurd hq (Nat.not_lt_zero _)
  have hrs : ∀ r ∈ e.rs, ∀ q, InRange r.1 r.2 q → JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ ¬ InRange (rspOf m0) 2888
      q := fun r hr q hq ↦ by
    simp only [RunEnv.rs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
    rcases hr with (rfl | rfl) | ⟨t, ht, rfl⟩
    · exact ⟨(R.inp q hq).1, (R.inp q hq).2.1⟩
    · exact ⟨(hpadB q hq).1, loF (hpadB q hq).2⟩
    · exact ⟨(htb t ht q hq).1, (htb t ht q hq).2.1⟩
  have hJB : ∀ q, e.J q → JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ ¬ FrW site3 (rspOf m0) q := fun q hq ↦ by
    rcases hq with ⟨b, hb, hq⟩ | ⟨w, hw, hq⟩ | ⟨r, hr, hq⟩
    · obtain rfl := List.mem_singleton.1 hb
      rw [hsz] at hq
      exact ⟨(R.col q hq).1, fun hx ↦ loF (R.col q hq).2 (frW_frame site3_ok hx)⟩
    · refine ⟨.frame h hS8 P (hwF w hw q hq), fun ⟨x, hx, hin⟩ ↦ ?_⟩
      obtain ⟨o, ho, hw⟩ := hws w hw
      obtain ⟨h1, h2⟩ := offs_ok o ho
      have h2 := h2 x hx
      have h3 : x.1 + x.2 ≤ 2888 := (site3_ok.frW x hx).1
      rw [hw, Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
      have h4 : 0 < x.2 := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0] at hin
        exact absurd hin (Nat.not_lt_zero _)
      rw [Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
      omega
    · exact ⟨(hrs r hr q hq).1, fun hx ↦ (hrs r hr q hq).2 (frW_frame site3_ok hx)⟩
  have hRd : ∀ q, e.Rd q → e.J q := fun q hq ↦ .inr hq
  have hinv : e.Inv s.dmem := by
    refine ⟨⟨R.words, fun r hr i hi ↦ (hrs r hr _ (inR _ hi)).1.mapped, fun b hb i hi ↦ ?_, fun w hw b hb i hi hc ↦ ?_⟩,
        R.padIn, htab⟩
    · obtain rfl := List.mem_singleton.1 hb
      rw [hsz] at hi
      exact (R.col _ (inR _ hi)).1.mapped
    · obtain rfl := List.mem_singleton.1 hb
      rw [hsz] at hc
      exact loF (R.col _ hc).2 (hwF w hw _ (inR _ hi))
  have hcell : ∀ i < 8, ¬ InRange e.col (8 * (e.slots * e.n)) (cell + BitVec.ofNat 64 i) ∧
      ¬ e.Rd (cell + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem (cell + BitVec.ofNat 64 i) :=
        .inl (.inr (.inr (.inr (.inl (inR _ hi)))))
    exact ⟨fun hc ↦ (R.col _ hc).1.pool hb, fun hc ↦ (hJB _ (hRd _ hc)).1.pool hb⟩
  exact ⟨hok, hinv, hcell, hJB⟩

omit [Host] in
/-- The job's column, as bytes. -/
theorem RunOk.size [Kraken.Labels] {S'' Sd : Nat} {e : RunEnv} (K : RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s) :
    (ProverAsm.Runtime.colBuf e.col e.slots e.nBlocks).size = 8 * (e.slots * e.n) :=
  ProverAsm.Witness.X64.Tramp.Run.colBuf_size K.ok.hn

omit [Host] in
/-- A claim writes the column only. -/
theorem RunOk.writes [Kraken.Labels] {S'' Sd : Nat} {e : RunEnv} (K : RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s)
    {c : Claim}
    (hq : blocksW (bufsRanges e.bufs) c q) : e.J q ∧ InRange e.col (8 * (e.slots * e.n)) q := by
  obtain ⟨g, -, hg⟩ := hq
  obtain ⟨b, hb, h1⟩ := inRanges_bufs.1 hg
  have h2 := b.inRange_of (K.ok.bufsOk.noWrap b hb) h1
  refine ⟨.inl ⟨b, hb, h2⟩, ?_⟩
  obtain rfl := List.mem_singleton.1 hb
  rwa [K.size] at h2

/-- **The facts stay** where the job's bytes do. -/
theorem RunOk.move {S'' Sd : Nat} {e : RunEnv} (K : RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s) {d : MachineData}
    (hag : ∀ q, e.J q → d.dmem.get? q = s.dmem.get? q) : RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e d := by
  have hm : ∀ q, e.J q → (d.dmem.get? q).isSome := fun q hq ↦ by rw [hag q hq]; exact (K.byte q hq).1.mapped
  exact ⟨K.ok, RunEnv.inv_of_agree (fun hw ↦ (K.ok.padOk hw).1) K.inv (fun q hq ↦ hag q (.inr hq)) hm, K.cellOff,
      fun q hq ↦
    ⟨⟨hm q hq, (K.byte q hq).1.pool, (K.byte q hq).1.off, (K.byte q hq).1.stack⟩, (K.byte q hq).2⟩⟩

omit [Host] in
/-- The inputs that the claims read are the state's. -/
theorem RunOk.inputs [Kraken.Labels] {S'' Sd : Nat} {e : RunEnv} (K : RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s)
    {d : DataMem}
    (hag : ∀ q, e.J q → d.get? q = s.dmem.get? q) : decodeInputs e.inp e.nInputs d = decodeInputs e.inp e.nInputs
    s.dmem :=
  decodeInputs_congr e.inp (by have := K.ok.inpNoWrap; unfold NoWrap at this; omega) _ _ fun p hp ↦
    hag p (.inr (.inr ⟨(e.inp, 200 * e.nInputs), by simp [RunEnv.rs], hp⟩))

/-- **`run`'s job at the site.** Its claims stop only where one of their two `calloc`s failed (`runCalls`). -/
theorem run_jobAt {k i : Nat} (hp : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code k) {kL kLin S'' Sd : Nat}
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    {e : RunEnv} (K : RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s) (hdata : e.data = rspOf m0 + 928#64)
    (h50 : e.slots = 50)
    (htasks : (reg s .rbx).toNat = e.nBlocks) (hl : ∀ q, InRange e.col (8 * (e.slots * e.n)) q → LooseF σ0 T sc fr m0 q)
    (hbud : rt.budget ≤ S'') (hd : DrainSpecMachine rt Sd cell sc.off) (hhu : HoleUnmapped s.dmem) :
    JobAt (site3At i) rt S σ0 T pool wp cell sc m0 l fr σ Sd (forEachJob runTrampoline e.data (addrOf runVtableLabel)
        e.nBlocks) e.J
      (fun _ ↦ e.Rd) (blocksW (bufsRanges e.bufs)) e.eff (InRange e.col (8 * (e.slots * e.n))) (ClaimNull (runCalls k)) s := by
  refine ⟨hdata, rfl, htasks.symm, ?_, K.byte, fun _ _ _ hq ↦ .inl (.inr hq), fun c q _ hq ↦ K.writes hq, fun q hq ↦
      .inl (hl q hq), ?_, ?_⟩
  · have h1 := K.ok.colNoWrap
    unfold NoWrap at h1
    rw [h50, K.ok.hn] at h1
    show e.nBlocks < _
    omega
  · intro o m slot out J₀ I hA hag hmap hJ
    exact run_dispatch hp hpL hpLin K.ok hbud hd (fun _ hx ↦ hx) hA (K.move hag).inv
      (fun q hq ↦ by rw [← Option.not_isSome, hmap, Option.not_isSome]; exact hhu q hq) K.cellOff hJ
  · intro m m' σ' l' hend hag q hq hw
    rw [run_end K.ok (K.move hag).inv K.cellOff hend hq]
    exact ite_eq_right hw

/-- **The column after the dispatch** is the model's, of the inputs at the site's start. -/
theorem run_column {S'' Sd : Nat} {e : RunEnv} (K : RunOk S σ0 T pool wp cell sc m0 l σ S'' Sd e s) {m m' : MachineData}
    {σ' : RtState}
    {l' : Nat → BitVec 64 × Nat}
    (hend : DrainEnd Sd T (forEachJob runTrampoline e.data (addrOf runVtableLabel) e.nBlocks) 0 e.eff
    (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l
      m m' σ' l') (hag : ∀ q, e.J q → m.dmem.get? q = s.dmem.get? q) (hq : ¬ WordsHole Sd T σ l (LateFree σ wp T sc.tbs)
          m q)
    (hc : InRange e.col (8 * (e.slots * e.n)) q) :
    m'.dmem.get? q = some (runVal e.shape e.col (decodeInputs e.inp e.nInputs s.dmem) q) := by
  rw [run_end K.ok (K.move hag).inv K.cellOff hend hq, ite_eq_left hc, K.inputs hag]

end

#guard_axioms run_facts
#guard_axioms run_jobAt
#guard_axioms run_column

end ProverAsm.Layout.X64.Build.D3
