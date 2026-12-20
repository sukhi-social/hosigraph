-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE CPP #-}
#if defined(darwin_HOST_OS)
{-# LANGUAGE CApiFFI #-}
#endif
-- |
-- Module      : Hosigraph.Internal.Sync
-- Description : fsync for files and directories (durability, not just flushing).
module Hosigraph.Internal.Sync (syncFile, syncDir, atomicReplace, createDirectoryDurable) where

import Control.Exception (bracket, catch, throwIO)
import Control.Monad (unless, when)
import System.Directory (createDirectory, doesDirectoryExist, renameFile)
import System.FilePath (dropTrailingPathSeparator, takeDirectory)
import System.IO.Error (isAlreadyExistsError, isPermissionError)
#if defined(mingw32_HOST_OS)
import Data.Bits ((.|.))
import System.Win32.File
  ( closeHandle, createFile, fILE_ATTRIBUTE_NORMAL, fILE_SHARE_DELETE, fILE_SHARE_READ
  , fILE_SHARE_WRITE, flushFileBuffers, gENERIC_WRITE, oPEN_EXISTING )
#else
import System.Posix.IO (OpenMode(ReadOnly), closeFd, defaultFileFlags, openFd)
import System.Posix.Unistd (fileSynchronise)
#endif
#if defined(darwin_HOST_OS)
import Foreign.C.Types (CInt(..))
import System.Posix.Types (Fd(..))
#endif

-- | Make a file's bytes durable.
syncFile :: FilePath -> IO ()
syncFile = fsyncPath

-- | Make a directory's entries (creates, renames) durable.
-- (A directory is opened read-only like a file; POSIX lets fsync work on that descriptor.)
--
-- On Windows this does nothing, for now.  A directory cannot be flushed there the way it is on
-- POSIX, and what to promise instead (say, renames done with MOVEFILE_WRITE_THROUGH) has not
-- been decided.  So on Windows a file that was synced stays, but a create or a rename may be
-- lost if the power goes at the wrong moment.
syncDir :: FilePath -> IO ()
#if defined(mingw32_HOST_OS)
syncDir _ = pure ()
#else
syncDir = fsyncPath
#endif

fsyncPath :: FilePath -> IO ()
#if defined(mingw32_HOST_OS)
-- FlushFileBuffers wants a handle that can write; the others may go on using the file meanwhile.
fsyncPath p = bracket open closeHandle flushFileBuffers
  where
    open  = createFile p gENERIC_WRITE share Nothing oPEN_EXISTING fILE_ATTRIBUTE_NORMAL Nothing
    share = fILE_SHARE_READ .|. fILE_SHARE_WRITE .|. fILE_SHARE_DELETE
#elif defined(darwin_HOST_OS)
-- On macOS @fsync@ hands the bytes to the drive and does not wait for the drive to keep them (its cache may still
-- lose them at a power cut); @F_FULLFSYNC@ does wait.  A file system that does not know it (some network and FUSE ones)
-- refuses it, and then plain @fsync@ is all there is.
fsyncPath p = bracket (openFd p ReadOnly defaultFileFlags) closeFd fullSync
  where
    fullSync fd@(Fd n) = do
      r <- c_fcntl n f_FULLFSYNC 0
      when (r == -1) (fileSynchronise fd)

-- fcntl takes variadic arguments; capi calls it through C, so the arguments are passed the way the platform wants them.
-- @safe@: it can take long, and the other Haskell threads must go on meanwhile.
foreign import capi safe "fcntl.h fcntl" c_fcntl :: CInt -> CInt -> CInt -> IO CInt
foreign import capi "fcntl.h value F_FULLFSYNC" f_FULLFSYNC :: CInt
#else
fsyncPath p = bracket (openFd p ReadOnly defaultFileFlags) closeFd fileSynchronise
#endif

-- | 'System.Directory.createDirectoryIfMissing' @True@, made durable: each directory it makes has its parent synced,
-- and the parent of @d@ itself is synced even when @d@ was there already.  (A file synced inside a directory that was
-- just made is not kept at a power cut if the directory's own name was not; and an earlier call may have made @d@ and
-- died before its sync, or another opener may have made it and not synced it yet.)
createDirectoryDurable :: FilePath -> IO ()
createDirectoryDurable d0 = do
  let d = dropTrailingPathSeparator d0
      parent = takeDirectory d
  there <- doesDirectoryExist d
  unless there $ do
    when (parent /= d) (createDirectoryDurable parent)
    createDirectory d `catch` \e -> unless (isAlreadyExistsError e) (throwIO e)
  -- A directory that was there already may sit in a parent we may pass through and not read (a service account
  -- under /var/lib, say); it opened before this sync was added, so it still does.  One we just made is synced strictly.
  -- The limit: a directory made by an earlier call whose sync was refused is "there already" to the next call, so the
  -- refusal is let go then, and that directory's name is not known to be durable (docs/guide/measurements.md, "Where the promise ends").
  when (parent /= d) $
    syncDir parent `catch` \e -> unless (there && isPermissionError e) (throwIO e)

-- | The "write new, then swap" step: @tmp@ must already be fully written.
-- fsync the new file, rename it over the target (atomic on POSIX), fsync the directory.
atomicReplace :: FilePath -> FilePath -> IO ()
atomicReplace tmp target = do
  syncFile tmp
  renameFile tmp target
  syncDir (takeDirectory target)
