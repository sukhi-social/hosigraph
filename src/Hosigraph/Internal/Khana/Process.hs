-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE CPP #-}
module Hosigraph.Internal.Khana.Process (killBackend, requestDeadline, defaultRequestMicros) where

import Control.Concurrent (forkIO)
import Control.Exception (throwIO)
import Control.Monad (void)
import System.Process
import System.Timeout (timeout)
#ifndef mingw32_HOST_OS
import System.Posix.Signals (sigKILL, signalProcessGroup)
import System.IO.Error (catchIOError, isDoesNotExistError)
#endif

-- The backend owns a new process group, including children of a launcher.
-- Kill it before closing pipes: closing a buffered writer can itself block.
killBackend :: ProcessHandle -> IO () -> IO ()
killBackend ph closePipes = do
#ifdef mingw32_HOST_OS
  terminateProcess ph
#else
  pid <- getPid ph
  mapM_ (\p -> signalProcessGroup sigKILL p `catchIOError` \e ->
                 if isDoesNotExistError e then pure () else ioError e) pid
#endif
  exited <- timeout (5 * 1000000) (waitForProcess ph)
  case exited of
    Just _ -> closePipes
    Nothing -> void (forkIO (void (waitForProcess ph) >> closePipes))

defaultRequestMicros :: Int
defaultRequestMicros = 5 * 60 * 1000000

requestDeadline :: Int -> IO a -> IO a
requestDeadline micros action = timeout micros action >>=
  maybe (throwIO (userError message)) pure
  where
    message
      | micros == defaultRequestMicros = "no answer within five minutes"
      | otherwise = "no answer within the request deadline"
